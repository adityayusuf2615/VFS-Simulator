import argparse
import math
import os
import struct
import sys
import time
import tkinter as tk
from tkinter import ttk, messagebox, simpledialog, filedialog


MAGIC = b"VFS1"
BLOCK_SIZE = 4096
INODE_SIZE = 64
N_DIRECT = 10
PTRS_PER_BLOCK = BLOCK_SIZE // 4
MAX_FILE_BLOCKS = N_DIRECT + PTRS_PER_BLOCK
ENTRY_SIZE = 64
MAX_NAME = ENTRY_SIZE - 4 - 1  # 59 byte

T_FREE, T_FILE, T_DIR = 0, 1, 2

SB_FMT = "<4s12I"
INODE_FMT = "<B3xIII10II4x"
ENTRY_FMT = "<I60s"
ROOT_INODE = 0


class VFSError(Exception):
    pass


def fmt_size(n):
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n} B" if unit == "B" else f"{n:.2f} {unit}"
        n /= 1024.0


def fmt_time(t):
    return time.strftime("%Y-%m-%d %H:%M", time.localtime(t))


# ----------------------------------------------------------------------------
# Inti Virtual File System
# ----------------------------------------------------------------------------
class VFS:
    def __init__(self, path):
        self.path = path
        self.f = None
        self.mounted = False
        self.cwd = []  # daftar nama direktori dari root

    # ---------------- I/O tingkat rendah ----------------
    def _read_at(self, off, n):
        self.f.seek(off)
        return self.f.read(n)

    def _write_at(self, off, data):
        self.f.seek(off)
        self.f.write(data)

    def read_block(self, n):
        return self._read_at(n * self.bs, self.bs)

    def write_block(self, n, data):
        self._write_at(n * self.bs, data.ljust(self.bs, b"\0"))

    # ---------------- Format / Mount ----------------
    def format(self, size_mb=10):
        if self.f:
            self.f.close()
            self.f = None
        size = int(size_mb * 1024 * 1024)
        total_blocks = size // BLOCK_SIZE
        if total_blocks < 16:
            raise VFSError("ukuran disk terlalu kecil (minimal 64 KB)")
        total_inodes = max(16, total_blocks // 4)
        ibm_blocks = math.ceil(total_inodes / 8 / BLOCK_SIZE)
        bbm_blocks = math.ceil(total_blocks / 8 / BLOCK_SIZE)
        itab_blocks = math.ceil(total_inodes * INODE_SIZE / BLOCK_SIZE)
        ibm_start = 1
        bbm_start = ibm_start + ibm_blocks
        itab_start = bbm_start + bbm_blocks
        data_start = itab_start + itab_blocks

        with open(self.path, "wb") as fh:  # bikin file kosong berukuran tetap
            fh.truncate(total_blocks * BLOCK_SIZE)

        self.f = open(self.path, "r+b")
        self.bs = BLOCK_SIZE
        self.total_blocks = total_blocks
        self.total_inodes = total_inodes
        self.ibm_start, self.ibm_blocks = ibm_start, ibm_blocks
        self.bbm_start, self.bbm_blocks = bbm_start, bbm_blocks
        self.itab_start, self.itab_blocks = itab_start, itab_blocks
        self.data_start = data_start
        self.free_blocks = total_blocks - data_start
        self.free_inodes = total_inodes
        self.ibm = bytearray(ibm_blocks * BLOCK_SIZE)
        self.bbm = bytearray(bbm_blocks * BLOCK_SIZE)
        for b in range(data_start):  # blok metadata ditandai terpakai
            self._bit_set(self.bbm, b, True)
        self.mounted = True
        self.cwd = []

        root = self.alloc_inode()  # harus 0
        assert root == ROOT_INODE
        self.write_inode(root, self._new_inode(T_DIR))
        self.commit()

    def mount(self):
        if not os.path.exists(self.path):
            raise VFSError(f"disk '{self.path}' belum ada. Jalankan: format")
        if self.f:
            self.f.close()
        self.f = open(self.path, "r+b")
        self.bs = BLOCK_SIZE
        self.load_meta()
        self.mounted = True
        self.cwd = []

    def load_meta(self):
        sb = struct.unpack(SB_FMT, self._read_at(0, struct.calcsize(SB_FMT)))
        if sb[0] != MAGIC:
            raise VFSError("file bukan disk VFS yang valid (magic salah)")
        (_, self.bs, self.total_blocks, self.total_inodes,
         self.ibm_start, self.ibm_blocks, self.bbm_start, self.bbm_blocks,
         self.itab_start, self.itab_blocks, self.data_start,
         self.free_blocks, self.free_inodes) = sb
        self.ibm = bytearray(self._read_at(self.ibm_start * self.bs, self.ibm_blocks * self.bs))
        self.bbm = bytearray(self._read_at(self.bbm_start * self.bs, self.bbm_blocks * self.bs))

    def commit(self):
        sb = struct.pack(SB_FMT, MAGIC, self.bs, self.total_blocks, self.total_inodes,
                         self.ibm_start, self.ibm_blocks, self.bbm_start, self.bbm_blocks,
                         self.itab_start, self.itab_blocks, self.data_start,
                         self.free_blocks, self.free_inodes)
        self.write_block(0, sb)
        self._write_at(self.ibm_start * self.bs, bytes(self.ibm))
        self._write_at(self.bbm_start * self.bs, bytes(self.bbm))
        self.f.flush()

    def rollback(self):
        """Buang perubahan bitmap/superblock yang belum di-commit."""
        self.load_meta()

    def close(self):
        if self.f:
            self.f.close()
            self.f = None

    # ---------------- Bitmap ----------------
    @staticmethod
    def _bit_get(bm, i):
        return (bm[i >> 3] >> (i & 7)) & 1

    @staticmethod
    def _bit_set(bm, i, v):
        if v:
            bm[i >> 3] |= 1 << (i & 7)
        else:
            bm[i >> 3] &= ~(1 << (i & 7)) & 0xFF

    def alloc_block(self):
        for b in range(self.data_start, self.total_blocks):
            if not self._bit_get(self.bbm, b):
                self._bit_set(self.bbm, b, True)
                self.free_blocks -= 1
                return b
        raise VFSError("disk penuh (tidak ada blok kosong)")

    def free_block(self, b):
        if b and self._bit_get(self.bbm, b):
            self._bit_set(self.bbm, b, False)
            self.free_blocks += 1

    def alloc_inode(self):
        for i in range(self.total_inodes):
            if not self._bit_get(self.ibm, i):
                self._bit_set(self.ibm, i, True)
                self.free_inodes -= 1
                return i
        raise VFSError("inode habis")

    def free_inode(self, i):
        if self._bit_get(self.ibm, i):
            self._bit_set(self.ibm, i, False)
            self.free_inodes += 1

    # ---------------- Inode ----------------
    @staticmethod
    def _new_inode(itype):
        now = int(time.time())
        return dict(type=itype, size=0, ctime=now, mtime=now,
                    direct=[0] * N_DIRECT, indirect=0)

    def read_inode(self, i):
        raw = self._read_at(self.itab_start * self.bs + i * INODE_SIZE, INODE_SIZE)
        v = struct.unpack(INODE_FMT, raw)
        return dict(type=v[0], size=v[1], ctime=v[2], mtime=v[3],
                    direct=list(v[4:4 + N_DIRECT]), indirect=v[4 + N_DIRECT])

    def write_inode(self, i, ino):
        raw = struct.pack(INODE_FMT, ino["type"], ino["size"], ino["ctime"], ino["mtime"],
                          *ino["direct"], ino["indirect"])
        self._write_at(self.itab_start * self.bs + i * INODE_SIZE, raw)

    def data_blocks(self, ino):
        blocks = [b for b in ino["direct"] if b]
        if ino["indirect"]:
            raw = self.read_block(ino["indirect"])
            blocks += [b for b in struct.unpack(f"<{PTRS_PER_BLOCK}I", raw) if b]
        return blocks

    def release_blocks(self, ino):
        for b in self.data_blocks(ino):
            self.free_block(b)
        self.free_block(ino["indirect"])
        ino["direct"] = [0] * N_DIRECT
        ino["indirect"] = 0
        ino["size"] = 0

    # ---------------- Data file ----------------
    def read_data(self, inum):
        ino = self.read_inode(inum)
        data = b"".join(self.read_block(b) for b in self.data_blocks(ino))
        return data[:ino["size"]]

    def write_data(self, inum, data):
        ino = self.read_inode(inum)
        n = math.ceil(len(data) / self.bs)
        if n > MAX_FILE_BLOCKS:
            raise VFSError(f"file terlalu besar (maks {fmt_size(MAX_FILE_BLOCKS * self.bs)})")
        need = n + (1 if n > N_DIRECT else 0)
        if need > self.free_blocks + len(self.data_blocks(ino)) + (1 if ino["indirect"] else 0):
            raise VFSError("disk penuh (ruang tidak cukup)")
        self.release_blocks(ino)
        blocks = [self.alloc_block() for _ in range(n)]
        for k, b in enumerate(blocks):
            self.write_block(b, data[k * self.bs:(k + 1) * self.bs])
        ino["direct"] = (blocks[:N_DIRECT] + [0] * N_DIRECT)[:N_DIRECT]
        if n > N_DIRECT:
            ind = self.alloc_block()
            extra = blocks[N_DIRECT:]
            self.write_block(ind, struct.pack(f"<{PTRS_PER_BLOCK}I",
                                              *(extra + [0] * (PTRS_PER_BLOCK - len(extra)))))
            ino["indirect"] = ind
        ino["size"] = len(data)
        ino["mtime"] = int(time.time())
        self.write_inode(inum, ino)

    # ---------------- Direktori ----------------
    def dir_read(self, inum):
        data = self.read_data(inum)
        out = []
        for k in range(0, len(data), ENTRY_SIZE):
            num, nm = struct.unpack(ENTRY_FMT, data[k:k + ENTRY_SIZE])
            out.append((nm.rstrip(b"\0").decode("utf-8", "replace"), num))
        return out

    def dir_write(self, inum, entries):
        data = b"".join(struct.pack(ENTRY_FMT, n, nm.encode("utf-8")) for nm, n in entries)
        self.write_data(inum, data)

    def dir_lookup(self, inum, name):
        for nm, n in self.dir_read(inum):
            if nm == name:
                return n
        return None

    # ---------------- Path ----------------
    def abspath(self, p):
        parts = [] if p.startswith("/") else self.cwd[:]
        for seg in p.split("/"):
            if seg in ("", "."):
                continue
            if seg == "..":
                if parts:
                    parts.pop()
            else:
                parts.append(seg)
        return parts

    def cwd_str(self):
        return "/" + "/".join(self.cwd)

    def resolve_parts(self, parts):
        cur = ROOT_INODE
        for seg in parts:
            if self.read_inode(cur)["type"] != T_DIR:
                raise VFSError(f"bukan folder: {seg}")
            nxt = self.dir_lookup(cur, seg)
            if nxt is None:
                raise VFSError(f"tidak ditemukan: {seg}")
            cur = nxt
        return cur

    def resolve(self, path):
        return self.resolve_parts(self.abspath(path))

    def split_parent(self, path):
        parts = self.abspath(path)
        if not parts:
            raise VFSError("path tidak valid untuk root '/'")
        name = parts[-1]
        if len(name.encode("utf-8")) > MAX_NAME:
            raise VFSError(f"nama terlalu panjang (maks {MAX_NAME} byte)")
        parent = self.resolve_parts(parts[:-1])
        if self.read_inode(parent)["type"] != T_DIR:
            raise VFSError("induk bukan folder")
        return parent, name, parts

    def _add_entry(self, parent, name, inum):
        ents = self.dir_read(parent)
        if any(n == name for n, _ in ents):
            raise VFSError(f"sudah ada: {name}")
        ents.append((name, inum))
        self.dir_write(parent, ents)

    def _del_entry(self, parent, name):
        self.dir_write(parent, [(n, i) for n, i in self.dir_read(parent) if n != name])

    # ---------------- Operasi tingkat tinggi ----------------
    def mkdir(self, path):
        parent, name, _ = self.split_parent(path)
        if self.dir_lookup(parent, name) is not None:
            raise VFSError(f"sudah ada: {path}")
        inum = self.alloc_inode()
        self.write_inode(inum, self._new_inode(T_DIR))
        self._add_entry(parent, name, inum)

    def create(self, path, data=b""):
        parent, name, _ = self.split_parent(path)
        if self.dir_lookup(parent, name) is not None:
            raise VFSError(f"sudah ada: {path}")
        inum = self.alloc_inode()
        self.write_inode(inum, self._new_inode(T_FILE))
        if data:
            self.write_data(inum, data)
        self._add_entry(parent, name, inum)

    def write(self, path, data, append=False):
        try:
            inum = self.resolve(path)
        except VFSError:
            return self.create(path, data)
        if self.read_inode(inum)["type"] != T_FILE:
            raise VFSError("target adalah folder")
        if append:
            data = self.read_data(inum) + data
        self.write_data(inum, data)

    def read(self, path):
        inum = self.resolve(path)
        if self.read_inode(inum)["type"] != T_FILE:
            raise VFSError("target adalah folder, bukan file")
        return self.read_data(inum)

    def _delete_tree(self, inum):
        ino = self.read_inode(inum)
        if ino["type"] == T_DIR:
            for _, child in self.dir_read(inum):
                self._delete_tree(child)
        self.release_blocks(ino)
        ino["type"] = T_FREE
        self.write_inode(inum, ino)
        self.free_inode(inum)

    def remove(self, path, recursive=False):
        parent, name, parts = self.split_parent(path)
        inum = self.dir_lookup(parent, name)
        if inum is None:
            raise VFSError(f"tidak ditemukan: {path}")
        if self.read_inode(inum)["type"] == T_DIR and self.dir_read(inum) and not recursive:
            raise VFSError("folder tidak kosong (gunakan: rm -r <folder>)")
        self._delete_tree(inum)
        self._del_entry(parent, name)

    def _copy_tree(self, src):
        ino = self.read_inode(src)
        new = self.alloc_inode()
        self.write_inode(new, self._new_inode(ino["type"]))
        if ino["type"] == T_FILE:
            self.write_data(new, self.read_data(src))
        else:
            self.dir_write(new, [(n, self._copy_tree(c)) for n, c in self.dir_read(src)])
        return new

    def _dest(self, src_name, dst):
        """Tentukan (parent, nama) tujuan; jika dst adalah folder, taruh di dalamnya."""
        parts = self.abspath(dst)
        try:
            d = self.resolve_parts(parts)
            if self.read_inode(d)["type"] == T_DIR:
                return d, src_name, parts + [src_name]
        except VFSError:
            pass
        parent, name, parts = self.split_parent(dst)
        return parent, name, parts

    def copy(self, src, dst, recursive=False):
        sp, sname, _ = self.split_parent(src)
        sinum = self.dir_lookup(sp, sname)
        if sinum is None:
            raise VFSError(f"tidak ditemukan: {src}")
        is_dir = self.read_inode(sinum)["type"] == T_DIR
        if is_dir and not recursive:
            raise VFSError("sumber adalah folder (gunakan: cp -r)")
        dp, dname, dparts = self._dest(sname, dst)
        if is_dir and dparts[:len(self.abspath(src))] == self.abspath(src):
            raise VFSError("tidak bisa menyalin folder ke dalam dirinya sendiri")
        if self.dir_lookup(dp, dname) is not None:
            raise VFSError(f"tujuan sudah ada: {dname}")
        new = self._copy_tree(sinum)
        self._add_entry(dp, dname, new)

    def move(self, src, dst):
        sp, sname, sparts = self.split_parent(src)
        sinum = self.dir_lookup(sp, sname)
        if sinum is None:
            raise VFSError(f"tidak ditemukan: {src}")
        dp, dname, dparts = self._dest(sname, dst)
        if dparts[:len(sparts)] == sparts:
            raise VFSError("tidak bisa memindahkan folder ke dalam dirinya sendiri")
        if self.dir_lookup(dp, dname) is not None:
            raise VFSError(f"tujuan sudah ada: {dname}")
        self._del_entry(sp, sname)
        self._add_entry(dp if dp != sp else sp, dname, sinum)

    # ---------------- Informasi ----------------
    def disk_info(self):
        used_b = self.total_blocks - self.free_blocks
        used_i = self.total_inodes - self.free_inodes
        return {
            "File disk": self.path,
            "Ukuran blok": f"{self.bs} byte",
            "Total blok": self.total_blocks,
            "  - Blok metadata": self.data_start,
            "  - Blok data total": self.total_blocks - self.data_start,
            "Blok terpakai": used_b,
            "Blok kosong": self.free_blocks,
            "Total Inode": self.total_inodes,
            "Inode terpakai": used_i,
            "Inode kosong": self.free_inodes,
            "Ukuran disk": fmt_size(self.total_blocks * self.bs),
            "Ruang terpakai": fmt_size((used_b - self.data_start) * self.bs),
            "Sisa ruang kosong": fmt_size(self.free_blocks * self.bs),
        }

    def stat(self, path):
        inum = self.resolve(path)
        ino = self.read_inode(inum)
        nb = len(self.data_blocks(ino)) + (1 if ino["indirect"] else 0)
        return {
            "Path": "/" + "/".join(self.abspath(path)),
            "Tipe": "folder" if ino["type"] == T_DIR else "file",
            "Inode": inum,
            "Ukuran": f"{ino['size']} byte ({fmt_size(ino['size'])})",
            "Blok dipakai": nb,
            "Dibuat": fmt_time(ino["ctime"]),
            "Diubah": fmt_time(ino["mtime"]),
        }

    def listdir(self, path="."):
        inum = self.resolve(path)
        ino = self.read_inode(inum)
        if ino["type"] != T_DIR:
            return [("/".join(self.abspath(path)[-1:]), inum, ino)]
        res = []
        for name, i in sorted(self.dir_read(inum), key=lambda e: e[0].lower()):
            res.append((name, i, self.read_inode(i)))
        return res

# ============================================================================
# GUI FILE MANAGER (mirip Windows Explorer)
# ============================================================================
C_META = "#6b7280"   # blok metadata
C_USED = "#3b82f6"   # blok data terpakai
C_FREE = "#e5e7eb"   # blok kosong
C_SEL = "#f59e0b"    # blok milik item terpilih

ICONS = {
    "txt": "📝", "md": "📝", "log": "📝", "py": "🐍", "js": "📜", "html": "🌐",
    "png": "🖼", "jpg": "🖼", "jpeg": "🖼", "gif": "🖼", "bmp": "🖼",
    "pdf": "📕", "doc": "📘", "docx": "📘", "xls": "📗", "xlsx": "📗",
    "ppt": "📙", "pptx": "📙", "zip": "📦", "rar": "📦", "7z": "📦",
    "mp3": "🎵", "wav": "🎵", "mp4": "🎬", "mkv": "🎬", "exe": "⚙", "csv": "📊",
}


def icon_for(name, is_dir):
    if is_dir:
        return "📁"
    ext = os.path.splitext(name)[1].lower().lstrip(".")
    return ICONS.get(ext, "📄")


def pjoin(base, name):
    return base.rstrip("/") + "/" + name


def parent_of(path):
    return path.rsplit("/", 1)[0] or "/"


def type_label(it):
    if it["dir"]:
        return "Folder"
    return f"File {it['ext'].upper()}" if it["ext"] else "File"


# ---------------------------------------------------------------- Tema warna
def _rgb(c):
    c = c.lstrip("#")
    return tuple(int(c[i:i + 2], 16) for i in (0, 2, 4))


def shade_color(c, f):
    return "#%02x%02x%02x" % tuple(min(255, int(x * f)) for x in _rgb(c))


def mix_color(c1, c2, r):
    a, b = _rgb(c1), _rgb(c2)
    return "#%02x%02x%02x" % tuple(int(a[i] * r + b[i] * (1 - r)) for i in range(3))


KIND_COLORS = {"dir": "#f59e0b", "doc": "#2563eb", "img": "#db2777", "code": "#059669",
               "media": "#7c3aed", "arch": "#ea580c", "other": "#64748b"}
KIND_EXT = {
    "doc": {"txt", "md", "log", "pdf", "doc", "docx", "ppt", "pptx", "rtf"},
    "img": {"png", "jpg", "jpeg", "gif", "bmp", "svg", "webp"},
    "code": {"py", "js", "html", "css", "json", "csv", "xls", "xlsx", "c", "cpp", "java", "xml"},
    "media": {"mp3", "wav", "mp4", "mkv", "avi", "mov"},
    "arch": {"zip", "rar", "7z", "tar", "gz", "kres", "huff", "rle"},
}


def kind_of(it):
    if it["dir"]:
        return "dir"
    for k, exts in KIND_EXT.items():
        if it["ext"] in exts:
            return k
    return "other"


THEMES = {
    "Ocean": dict(bg="#eaf1fb", header="#1e3a8a", header2="#3b82f6", header_fg="#ffffff",
                  toolbar="#d6e4fa", surface="#ffffff", side="#f3f7ff", row_alt="#eef4ff",
                  fg="#0f172a", muted="#64748b", accent="#2563eb", accent_fg="#ffffff",
                  sel_bg="#bfdbfe", sel_fg="#0f172a", status="#1e3a8a", status_fg="#ffffff",
                  border="#bcd0f0", map_meta="#64748b", map_used="#3b82f6", map_free="#dbe5f5",
                  map_sel="#f59e0b",
                  btn=dict(nav="#2563eb", create="#16a34a", io="#0891b2", clip="#d97706",
                           edit="#7c3aed", danger="#dc2626", view="#0d9488")),
    "Sunset": dict(bg="#fff3ea", header="#9a3412", header2="#f97316", header_fg="#ffffff",
                   toolbar="#ffe0c8", surface="#fffdfb", side="#fff0e4", row_alt="#fff1e5",
                   fg="#1c1917", muted="#78716c", accent="#ea580c", accent_fg="#ffffff",
                   sel_bg="#fed7aa", sel_fg="#1c1917", status="#7c2d12", status_fg="#ffffff",
                   border="#f5c7a3", map_meta="#78716c", map_used="#f97316", map_free="#f3e0d0",
                   map_sel="#2563eb",
                   btn=dict(nav="#ea580c", create="#16a34a", io="#0284c7", clip="#ca8a04",
                            edit="#9333ea", danger="#dc2626", view="#be185d")),
    "Forest": dict(bg="#ecf7ef", header="#14532d", header2="#22c55e", header_fg="#ffffff",
                   toolbar="#d2eedb", surface="#ffffff", side="#f1faf3", row_alt="#eef9f1",
                   fg="#052e16", muted="#4b6358", accent="#16a34a", accent_fg="#ffffff",
                   sel_bg="#bbf7d0", sel_fg="#052e16", status="#14532d", status_fg="#ffffff",
                   border="#b7dfc3", map_meta="#4b6358", map_used="#16a34a", map_free="#d9eadf",
                   map_sel="#f59e0b",
                   btn=dict(nav="#16a34a", create="#0d9488", io="#2563eb", clip="#d97706",
                            edit="#7c3aed", danger="#dc2626", view="#0891b2")),
    "Gelap": dict(bg="#0f172a", header="#020617", header2="#6366f1", header_fg="#f8fafc",
                  toolbar="#1e293b", surface="#111c33", side="#0b1326", row_alt="#16233f",
                  fg="#e2e8f0", muted="#94a3b8", accent="#6366f1", accent_fg="#ffffff",
                  sel_bg="#3730a3", sel_fg="#ffffff", status="#020617", status_fg="#cbd5e1",
                  border="#334155", map_meta="#475569", map_used="#6366f1", map_free="#1e293b",
                  map_sel="#f59e0b",
                  btn=dict(nav="#6366f1", create="#10b981", io="#06b6d4", clip="#d97706",
                           edit="#a855f7", danger="#ef4444", view="#14b8a6")),
}


class FileManager(tk.Tk):
    ICON_W = ICON_H = 100
    MAP_W, MAP_H = 280, 200

    def __init__(self, disk, size_mb, theme="Ocean"):
        super().__init__()
        self.title("VFS File Manager")
        self.geometry("1280x760")
        self.minsize(1000, 620)

        self.v = VFS(disk)
        self.T = THEMES[theme]
        self.theme_var = tk.StringVar(value=theme)
        self._ready = False
        self.clip = None                 # ("copy"/"cut", [path, ...])
        self.items = []                  # item di folder aktif (atau hasil cari)
        self.item_map = {}
        self.sel = []                    # path absolut item terpilih
        self.sel_blocks = set()
        self.rects = []
        self.hist, self.hpos = [[]], 0
        self.sort_col, self.sort_rev = "name", False
        self.drag = None
        self.anchor = 0
        self.cur_mode = "detail"
        self._cols = 1
        self._icv_w = 0
        self._suppress = False
        self._suppress_tree = False
        self._no_search_cb = False

        self.view_mode = tk.StringVar(value="detail")
        self.show_detail = tk.BooleanVar(value=True)
        self.search_var = tk.StringVar()
        self.search_var.trace_add("write", self.on_search)

        self._build_ui()
        self._startup(size_mb)
        self._ready = True

    # ===================================================================== UI
    def _build_ui(self):
        self.style = ttk.Style(self)
        try:
            self.style.theme_use("clam")
        except tk.TclError:
            pass
        self.tbtns = []                  # (tombol, peran warna)
        self.legend = []                 # (label warna, kunci tema)
        self.hdr_disk = tk.StringVar(value="")
        self._build_menu()

        # -- header berwarna
        self.hdr = tk.Frame(self)
        self.hdr.pack(fill="x")
        self.hdr_icon = tk.Label(self.hdr, text="💽", font=("Segoe UI Emoji", 22))
        self.hdr_icon.pack(side="left", padx=(14, 6), pady=6)
        self.hdr_box = tk.Frame(self.hdr)
        self.hdr_box.pack(side="left")
        self.hdr_title = tk.Label(self.hdr_box, text="VFS File Manager", font=("Segoe UI", 15, "bold"), anchor="w")
        self.hdr_title.pack(anchor="w")
        self.hdr_sub = tk.Label(self.hdr_box, text=f"Virtual File System  •  {os.path.basename(self.v.path)}",
                                font=("Segoe UI", 9), anchor="w")
        self.hdr_sub.pack(anchor="w")
        self.hdr_chip = tk.Label(self.hdr, textvariable=self.hdr_disk, font=("Segoe UI", 10, "bold"),
                                 padx=14, pady=5)
        self.hdr_chip.pack(side="right", padx=14)
        self.stripe = tk.Frame(self, height=4)
        self.stripe.pack(fill="x")

        # -- baris navigasi
        nav = ttk.Frame(self, style="Toolbar.TFrame", padding=(10, 8, 10, 4))
        nav.pack(fill="x")
        for txt, cmd in (("◀", self.go_back), ("▶", self.go_forward), ("▲", self.go_up)):
            self._tbtn(nav, txt, cmd, "nav", padx=9).pack(side="left", padx=2)
        self._tbtn(nav, "✕", self.clear_search, "danger", padx=9).pack(side="right")
        self.ent_search = ttk.Entry(nav, textvariable=self.search_var, width=26)
        self.ent_search.pack(side="right", padx=(0, 2))
        ttk.Label(nav, text="🔍 Cari:", style="Toolbar.TLabel").pack(side="right", padx=(8, 2))
        self.addr_var = tk.StringVar(value="/")
        addr = ttk.Entry(nav, textvariable=self.addr_var, font=("Consolas", 10))
        addr.pack(side="left", fill="x", expand=True, padx=8)
        addr.bind("<Return>", self.go_address)

        # -- baris tombol aksi (warna berbeda per kelompok)
        act = ttk.Frame(self, style="Toolbar.TFrame", padding=(10, 2, 10, 8))
        act.pack(fill="x")

        def btn(text, cmd, role):
            self._tbtn(act, text, cmd, role).pack(side="left", padx=2)

        def sep():
            ttk.Separator(act, orient="vertical").pack(side="left", fill="y", padx=7)

        btn("📁 Folder Baru", self.do_mkdir, "create")
        btn("📄 File Baru", self.do_newfile, "create")
        sep()
        btn("⬆ Import", self.do_import, "io")
        btn("⬇ Export", self.do_export, "io")
        sep()
        btn("✂ Potong", self.do_cut, "clip")
        btn("📋 Salin", self.do_copy, "clip")
        btn("📌 Tempel", self.do_paste, "clip")
        sep()
        btn("✏ Rename", self.do_rename, "edit")
        btn("🗑 Hapus", self.do_delete, "danger")
        self.btn_view = self._tbtn(act, "🔲 Ikon", self.toggle_view, "view")
        self.btn_view.pack(side="right")
        self._tbtn(act, "ℹ Panel Detail", self.toggle_detail_btn, "view").pack(side="right", padx=4)

        # -- status bar (dipasang sebelum panel utama agar tetap di bawah)
        self.sbar = tk.Frame(self)
        self.sbar.pack(side="bottom", fill="x")
        self.st_left, self.st_mid, self.st_right = tk.StringVar(), tk.StringVar(), tk.StringVar()
        self.sb_labels = [
            tk.Label(self.sbar, textvariable=self.st_left, width=20, anchor="w", padx=10, pady=3),
            tk.Label(self.sbar, textvariable=self.st_mid, anchor="w", padx=10, pady=3),
            tk.Label(self.sbar, textvariable=self.st_right, anchor="e", padx=10, pady=3),
        ]
        self.sb_labels[0].pack(side="left")
        self.sb_labels[1].pack(side="left")
        self.sb_labels[2].pack(side="right")

        # -- panel utama
        self.pw = ttk.PanedWindow(self, orient="horizontal")
        self.pw.pack(fill="both", expand=True, padx=8, pady=8)

        # sidebar
        side = ttk.Frame(self.pw)
        ttk.Label(side, text="📂  Folder", style="Side.TLabel").pack(fill="x")
        card = ttk.LabelFrame(side, text="Penyimpanan", padding=8, style="Card.TLabelframe")
        card.pack(side="bottom", fill="x", pady=(8, 0))
        ttk.Label(card, text="💽 Disk VFS", style="Big.TLabel").pack(anchor="w")
        self.card_bar = ttk.Progressbar(card, maximum=100, style="Ok.Horizontal.TProgressbar")
        self.card_bar.pack(fill="x", pady=5)
        self.card_txt = ttk.Label(card, text="", justify="left", style="Card.TLabel")
        self.card_txt.pack(anchor="w")
        tf = ttk.Frame(side)
        tf.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(tf, show="tree", selectmode="browse", style="Side.Treeview")
        self.tree.column("#0", width=210)
        tsb = ttk.Scrollbar(tf, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=tsb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        tsb.pack(side="right", fill="y")
        self.tree.bind("<<TreeviewSelect>>", self.on_tree_select)
        self.pw.add(side, weight=0)

        # area konten (tampilan Detail + tampilan Ikon)
        content = ttk.Frame(self.pw)
        self.detail_frame = ttk.Frame(content)
        self.lst = ttk.Treeview(self.detail_frame, show=("tree", "headings"),
                                columns=("lokasi", "mtime", "tipe", "ukuran"), selectmode="extended")
        self.lst.column("#0", width=270, anchor="w")
        self.lst.column("lokasi", width=150, anchor="w")
        self.lst.column("mtime", width=130, anchor="center")
        self.lst.column("tipe", width=90, anchor="center")
        self.lst.column("ukuran", width=90, anchor="e")
        lsb = ttk.Scrollbar(self.detail_frame, orient="vertical", command=self.lst.yview)
        self.lst.configure(yscrollcommand=lsb.set)
        self.lst.pack(side="left", fill="both", expand=True)
        lsb.pack(side="right", fill="y")
        self._update_headings()
        self.lst.bind("<<TreeviewSelect>>", self.on_lst_select)
        self.lst.bind("<Double-1>", self.on_lst_double)
        self.lst.bind("<ButtonPress-1>", self.lst_press)
        self.lst.bind("<B1-Motion>", self.lst_motion)
        self.lst.bind("<ButtonRelease-1>", self.lst_release)
        for ev in ("<Button-3>", "<Button-2>"):
            self.lst.bind(ev, self.on_lst_right)
        self._bind_keys(self.lst)

        self.icon_frame = ttk.Frame(content)
        self.icv = tk.Canvas(self.icon_frame, highlightthickness=0, takefocus=1)
        isb = ttk.Scrollbar(self.icon_frame, orient="vertical", command=self.icv.yview)
        self.icv.configure(yscrollcommand=isb.set)
        self.icv.pack(side="left", fill="both", expand=True)
        isb.pack(side="right", fill="y")
        self.icv.bind("<Configure>", self.on_icv_configure)
        self.icv.bind("<ButtonPress-1>", self.ic_press)
        self.icv.bind("<B1-Motion>", self.ic_motion)
        self.icv.bind("<ButtonRelease-1>", self.ic_release)
        self.icv.bind("<Double-1>", self.ic_double)
        for ev in ("<Button-3>", "<Button-2>"):
            self.icv.bind(ev, self.on_ic_right)
        self.icv.bind("<MouseWheel>", lambda e: self.icv.yview_scroll(int(-e.delta / 120), "units"))
        self.icv.bind("<Button-4>", lambda e: self.icv.yview_scroll(-1, "units"))
        self.icv.bind("<Button-5>", lambda e: self.icv.yview_scroll(1, "units"))
        self._bind_keys(self.icv)

        self.detail_frame.pack(fill="both", expand=True)
        self.pw.add(content, weight=1)

        # panel detail (kanan)
        self.right = ttk.Frame(self.pw, style="Card.TFrame")
        top = ttk.Frame(self.right, style="Card.TFrame", padding=(8, 8))
        top.pack(fill="x")
        self.d_icon = ttk.Label(top, text="📁", font=("Segoe UI Emoji", 34), style="Card.TLabel")
        self.d_icon.pack(side="left")
        tx = ttk.Frame(top, style="Card.TFrame")
        tx.pack(side="left", padx=8, fill="x", expand=True)
        self.d_name = ttk.Label(tx, text="", style="Big.TLabel", wraplength=190, justify="left")
        self.d_name.pack(anchor="w")
        self.d_type = ttk.Label(tx, text="", style="Muted.TLabel")
        self.d_type.pack(anchor="w")
        self.d_info = ttk.Label(self.right, text="", justify="left", font=("Segoe UI", 9),
                                padding=(8, 0), style="Card.TLabel")
        self.d_info.pack(fill="x", anchor="w")
        pv = ttk.LabelFrame(self.right, text="Pratinjau", padding=4, style="Card.TLabelframe")
        pv.pack(fill="x", padx=6, pady=6)
        self.preview = tk.Text(pv, height=7, width=34, wrap="word", font=("Consolas", 9),
                               relief="flat", state="disabled")
        self.preview.pack(fill="x")
        mp = ttk.LabelFrame(self.right, text="Peta Blok Disk", padding=6, style="Card.TLabelframe")
        mp.pack(fill="both", expand=True, padx=6, pady=(0, 6))
        self.map = tk.Canvas(mp, width=self.MAP_W, height=self.MAP_H, highlightthickness=1)
        self.map.pack()
        leg = ttk.Frame(mp, style="Card.TFrame")
        leg.pack(fill="x", pady=(6, 0))
        for key, txt in [("map_meta", "Metadata"), ("map_used", "Terpakai"),
                         ("map_free", "Kosong"), ("map_sel", "Dipilih")]:
            sw = tk.Label(leg, width=2)
            sw.pack(side="left", padx=(0, 2))
            self.legend.append((sw, key))
            ttk.Label(leg, text=txt, font=("Segoe UI", 8), style="Card.TLabel").pack(side="left", padx=(0, 6))
        self.pw.add(self.right, weight=0)

        # menu klik kanan
        self.menu_item = tk.Menu(self, tearoff=0)
        for label, cmd in [("Buka", self.open_selected), ("Potong", self.do_cut), ("Salin", self.do_copy),
                           ("Rename", self.do_rename), ("Export", self.do_export), ("Hapus", self.do_delete)]:
            self.menu_item.add_command(label=label, command=cmd)
        self.menu_bg = tk.Menu(self, tearoff=0)
        for label, cmd in [("Folder Baru", self.do_mkdir), ("File Baru", self.do_newfile),
                           ("Tempel", self.do_paste), ("Import", self.do_import),
                           ("Pilih Semua", self.select_all), ("Refresh", self.refresh)]:
            self.menu_bg.add_command(label=label, command=cmd)

        # pintasan global
        self.bind("<F5>", self.refresh)
        self.bind("<Alt-Left>", lambda e: self.go_back())
        self.bind("<Alt-Right>", lambda e: self.go_forward())
        self.bind("<Control-f>", lambda e: self.ent_search.focus_set())
        self.bind("<Control-Shift-N>", lambda e: self.do_mkdir())

        self.apply_theme()

    def _build_menu(self):
        mb = tk.Menu(self)
        m = tk.Menu(mb, tearoff=0)
        m.add_command(label="Folder Baru", accelerator="Ctrl+Shift+N", command=self.do_mkdir)
        m.add_command(label="File Baru", command=self.do_newfile)
        m.add_separator()
        m.add_command(label="Import File...", command=self.do_import)
        m.add_command(label="Import Folder...", command=self.do_import_folder)
        m.add_command(label="Export...", command=self.do_export)
        m.add_separator()
        m.add_command(label="Format Disk...", command=self.do_format)
        m.add_command(label="Keluar", command=self.destroy)
        mb.add_cascade(label="File", menu=m)

        m = tk.Menu(mb, tearoff=0)
        m.add_command(label="Potong", accelerator="Ctrl+X", command=self.do_cut)
        m.add_command(label="Salin", accelerator="Ctrl+C", command=self.do_copy)
        m.add_command(label="Tempel", accelerator="Ctrl+V", command=self.do_paste)
        m.add_separator()
        m.add_command(label="Rename", accelerator="F2", command=self.do_rename)
        m.add_command(label="Hapus", accelerator="Del", command=self.do_delete)
        m.add_command(label="Pilih Semua", accelerator="Ctrl+A", command=self.select_all)
        mb.add_cascade(label="Edit", menu=m)

        m = tk.Menu(mb, tearoff=0)
        m.add_radiobutton(label="Ikon Besar", variable=self.view_mode, value="icon", command=self.refresh_content)
        m.add_radiobutton(label="Detail", variable=self.view_mode, value="detail", command=self.refresh_content)
        m.add_separator()
        m.add_checkbutton(label="Panel Detail", variable=self.show_detail, command=self.toggle_detail)
        m.add_command(label="Refresh", accelerator="F5", command=self.refresh)
        tm = tk.Menu(m, tearoff=0)
        for name in THEMES:
            tm.add_radiobutton(label=name, variable=self.theme_var, value=name, command=self.apply_theme)
        m.add_separator()
        m.add_cascade(label="🎨 Tema Warna", menu=tm)
        mb.add_cascade(label="Lihat", menu=m)

        m = tk.Menu(mb, tearoff=0)
        m.add_command(label="Cara pakai & pintasan", command=self.show_help)
        mb.add_cascade(label="Bantuan", menu=m)
        self.config(menu=mb)

    def _bind_keys(self, w):
        def b(seq, fn):
            w.bind(seq, lambda e: (fn(), "break")[1])
        b("<Delete>", self.do_delete)
        b("<F2>", self.do_rename)
        b("<Return>", self.open_selected)
        b("<BackSpace>", self.go_up)
        b("<Control-a>", self.select_all)
        b("<Control-c>", self.do_copy)
        b("<Control-x>", self.do_cut)
        b("<Control-v>", self.do_paste)

    def _tbtn(self, parent, text, cmd, role, padx=11):
        b = tk.Button(parent, text=text, command=cmd, fg="white", activeforeground="white",
                      relief="flat", bd=0, padx=padx, pady=6, cursor="hand2",
                      font=("Segoe UI", 9, "bold"))
        b.bind("<Enter>", lambda e, b=b, r=role: b.config(bg=shade_color(self.T["btn"][r], 0.85)))
        b.bind("<Leave>", lambda e, b=b, r=role: b.config(bg=self.T["btn"][r]))
        self.tbtns.append((b, role))
        return b

    def apply_theme(self, *_):
        t = self.T = THEMES[self.theme_var.get()]
        s = self.style
        self.configure(bg=t["bg"])
        s.configure(".", background=t["bg"], foreground=t["fg"], font=("Segoe UI", 10))
        s.configure("TFrame", background=t["bg"])
        s.configure("Toolbar.TFrame", background=t["toolbar"])
        s.configure("Card.TFrame", background=t["surface"])
        s.configure("TLabel", background=t["bg"], foreground=t["fg"])
        s.configure("Toolbar.TLabel", background=t["toolbar"], foreground=t["fg"], font=("Segoe UI", 9, "bold"))
        s.configure("Card.TLabel", background=t["surface"], foreground=t["fg"])
        s.configure("Muted.TLabel", background=t["surface"], foreground=t["muted"])
        s.configure("Big.TLabel", background=t["surface"], foreground=t["accent"], font=("Segoe UI", 11, "bold"))
        s.configure("Side.TLabel", background=t["accent"], foreground=t["accent_fg"],
                    font=("Segoe UI", 10, "bold"), padding=(10, 6))
        s.configure("Card.TLabelframe", background=t["surface"], bordercolor=t["border"], relief="solid")
        s.configure("Card.TLabelframe.Label", background=t["surface"], foreground=t["accent"],
                    font=("Segoe UI", 9, "bold"))
        s.configure("TEntry", fieldbackground=t["surface"], foreground=t["fg"], insertcolor=t["fg"],
                    bordercolor=t["border"], lightcolor=t["border"], darkcolor=t["border"], padding=4)
        s.configure("TSeparator", background=t["border"])
        s.configure("TPanedwindow", background=t["bg"])
        s.configure("Treeview", background=t["surface"], fieldbackground=t["surface"], foreground=t["fg"],
                    rowheight=28, borderwidth=0, font=("Segoe UI", 10))
        s.map("Treeview", background=[("selected", t["sel_bg"])], foreground=[("selected", t["sel_fg"])])
        s.configure("Side.Treeview", background=t["side"], fieldbackground=t["side"], foreground=t["fg"],
                    rowheight=30, borderwidth=0, font=("Segoe UI", 10))
        s.map("Side.Treeview", background=[("selected", t["accent"])], foreground=[("selected", t["accent_fg"])])
        s.configure("Treeview.Heading", background=t["accent"], foreground=t["accent_fg"],
                    font=("Segoe UI", 9, "bold"), relief="flat", padding=6)
        s.map("Treeview.Heading", background=[("active", shade_color(t["accent"], 0.85))])
        s.configure("Vertical.TScrollbar", background=t["accent"], troughcolor=t["bg"], bordercolor=t["bg"],
                    arrowcolor=t["accent_fg"])
        s.map("Vertical.TScrollbar", background=[("active", shade_color(t["accent"], 0.85))])
        for name, col in (("Ok", "#22c55e"), ("Warn", "#f59e0b"), ("Full", "#ef4444")):
            s.configure(f"{name}.Horizontal.TProgressbar", troughcolor=t["map_free"], background=col,
                        lightcolor=col, darkcolor=col, bordercolor=t["border"])

        # warna baris daftar: selang-seling + warna per jenis file
        self.lst.tag_configure("even", background=t["surface"])
        self.lst.tag_configure("odd", background=t["row_alt"])
        for k, c in KIND_COLORS.items():
            self.lst.tag_configure(k, foreground=c)
        self.lst.tag_configure("dir", font=("Segoe UI", 10, "bold"))

        # widget tk biasa
        for w in (self.hdr, self.hdr_icon, self.hdr_box, self.hdr_title, self.hdr_sub):
            w.config(bg=t["header"])
        self.hdr_icon.config(fg=t["header_fg"])
        self.hdr_title.config(fg=t["header_fg"])
        self.hdr_sub.config(fg=mix_color(t["header_fg"], t["header"], 0.7))
        self.hdr_chip.config(bg=t["header2"], fg="white")
        self.stripe.config(bg=t["header2"])
        for b, role in self.tbtns:
            b.config(bg=t["btn"][role])
        self.sbar.config(bg=t["status"])
        for lb in self.sb_labels:
            lb.config(bg=t["status"], fg=t["status_fg"], font=("Segoe UI", 9))
        self.icv.config(bg=t["surface"])
        self.preview.config(bg=t["row_alt"], fg=t["fg"], insertbackground=t["fg"])
        self.map.config(bg=t["surface"], highlightbackground=t["border"])
        for sw, key in self.legend:
            sw.config(bg=t[key])
        if self._ready:
            self.refresh()

    # ================================================================ Utilitas
    def _startup(self, size_mb):
        try:
            if os.path.exists(self.v.path):
                self.v.mount()
            elif messagebox.askyesno("Disk belum ada",
                                     f"'{self.v.path}' belum ada.\nBuat disk baru ({size_mb:g} MB)?"):
                self.v.format(size_mb)
        except VFSError as e:
            messagebox.showerror("Error", str(e))
        self.refresh()

    def say(self, msg):
        self.st_mid.set(msg)

    def _ok(self):
        if not self.v.mounted:
            messagebox.showinfo("Belum ada disk", "Pilih menu File > Format Disk untuk membuat disk baru.")
            return False
        return True

    def run(self, fn, *a, **kw):
        """Jalankan operasi VFS lalu simpan. Jika gagal, tampilkan pesan
        (keadaan yang konsisten tetap disimpan agar disk tidak rusak)."""
        try:
            fn(*a, **kw)
            self.v.commit()
            return True
        except (VFSError, OSError) as e:
            messagebox.showerror("Error", str(e))
            try:
                self.v.commit()
            except Exception:
                pass
            return False

    def unique_name(self, base, ext=""):
        names = {n for n, _ in self.v.dir_read(self.v.resolve("."))}
        cand, i = base + ext, 2
        while cand in names:
            cand = f"{base} ({i}){ext}"
            i += 1
        return cand

    def _ask_name(self, title, prompt, initial=""):
        name = simpledialog.askstring(title, prompt, initialvalue=initial, parent=self)
        if name is None:
            return None
        name = name.strip()
        if not name or "/" in name or "\\" in name or name in (".", ".."):
            messagebox.showerror("Nama tidak valid", "Nama kosong atau mengandung karakter / atau \\.")
            return None
        return name

    # ================================================================ Refresh
    def refresh(self, *_):
        if not self.v.mounted:
            self.items, self.item_map, self.sel = [], {}, []
            self._fill_list()
            self.st_left.set("Belum ada disk")
            return
        try:
            self.v.resolve(".")
        except VFSError:
            self.v.cwd = []
        self.addr_var.set(self.v.cwd_str())
        self._refresh_tree()
        self._refresh_disk()
        self.refresh_content()

    def _refresh_tree(self):
        self._suppress_tree = True
        self.tree.delete(*self.tree.get_children())
        self.tree.insert("", "end", iid="/", text="💽 Disk VFS (root)", open=True)

        def add(parent, inum, base):
            for name, child in sorted(self.v.dir_read(inum), key=lambda e: e[0].lower()):
                if self.v.read_inode(child)["type"] == T_DIR:
                    iid = pjoin(base, name)
                    self.tree.insert(parent, "end", iid=iid, text="📁 " + name, open=True)
                    add(iid, child, iid)
        add("/", ROOT_INODE, "/")
        cur = self.v.cwd_str()
        if self.tree.exists(cur):
            self.tree.selection_set(cur)
            self.tree.see(cur)
        self._suppress_tree = False

    def _refresh_disk(self):
        v = self.v
        data_total = v.total_blocks - v.data_start
        used = data_total - v.free_blocks
        pct = used / data_total * 100 if data_total else 0
        self.card_bar["value"] = pct
        self.card_bar.config(style=("Ok" if pct < 60 else "Warn" if pct < 85 else "Full")
                             + ".Horizontal.TProgressbar")
        self.card_txt.config(text=(
            f"{fmt_size(v.free_blocks * v.bs)} bebas dari {fmt_size(data_total * v.bs)}\n"
            f"{pct:.1f}% terpakai\n"
            f"Inode: {v.total_inodes - v.free_inodes}/{v.total_inodes}   Blok: {v.bs} B"))
        self.hdr_disk.set(f"💾 {fmt_size(v.free_blocks * v.bs)} bebas dari {fmt_size(data_total * v.bs)}")
        self._draw_map()

    def collect(self):
        q = self.search_var.get().strip().lower()
        items = []
        if q:
            def walk(parts, inum):
                for name, child in self.v.dir_read(inum):
                    if len(items) >= 500:
                        return
                    ino = self.v.read_inode(child)
                    path = "/" + "/".join(parts + [name])
                    if q in name.lower():
                        items.append(self._mk(name, path, child, ino, "/" + "/".join(parts)))
                    if ino["type"] == T_DIR:
                        walk(parts + [name], child)
            walk(list(self.v.cwd), self.v.resolve("."))
        else:
            base = self.v.cwd_str()
            for name, child in self.v.dir_read(self.v.resolve(".")):
                items.append(self._mk(name, pjoin(base, name), child, self.v.read_inode(child), base))
        return items

    @staticmethod
    def _mk(name, path, inum, ino, loc):
        is_dir = ino["type"] == T_DIR
        return {"name": name, "path": path, "inum": inum, "dir": is_dir, "size": ino["size"],
                "mtime": ino["mtime"], "ctime": ino["ctime"], "loc": loc,
                "icon": icon_for(name, is_dir),
                "ext": "" if is_dir else os.path.splitext(name)[1].lower().lstrip(".")}

    def sort_items(self):
        keys = {"name": lambda i: i["name"].lower(), "mtime": lambda i: i["mtime"],
                "type": lambda i: (i["ext"], i["name"].lower()), "size": lambda i: i["size"],
                "loc": lambda i: (i["loc"].lower(), i["name"].lower())}
        self.items.sort(key=keys[self.sort_col], reverse=self.sort_rev)
        self.items.sort(key=lambda i: not i["dir"])      # folder selalu di atas

    def sort_by(self, col):
        if self.sort_col == col:
            self.sort_rev = not self.sort_rev
        else:
            self.sort_col, self.sort_rev = col, False
        self._update_headings()
        self.refresh_content()

    def _update_headings(self):
        arrow = " ▼" if self.sort_rev else " ▲"
        cols = [("#0", "Nama", "name"), ("lokasi", "Lokasi", "loc"), ("mtime", "Diubah", "mtime"),
                ("tipe", "Tipe", "type"), ("ukuran", "Ukuran", "size")]
        for cid, label, key in cols:
            self.lst.heading(cid, text=label + (arrow if self.sort_col == key else ""),
                             command=lambda k=key: self.sort_by(k))

    def refresh_content(self, *_):
        if not self.v.mounted:
            return
        try:
            self.items = self.collect()
        except VFSError as e:
            messagebox.showerror("Error", str(e))
            self.items = []
        self.sort_items()
        self.item_map = {i["path"]: i for i in self.items}
        self.sel = [p for p in self.sel if p in self.item_map]
        searching = bool(self.search_var.get().strip())
        self.cur_mode = "detail" if searching else self.view_mode.get()
        self._show_mode()
        if self.cur_mode == "detail":
            self._fill_list()
        else:
            self.update_idletasks()
            self._draw_icons()
        self.st_left.set(f"{len(self.items)} " + ("hasil pencarian" if searching else "item"))
        self.st_right.set(f"Sisa ruang: {fmt_size(self.v.free_blocks * self.v.bs)}")
        self.btn_view.config(text="🔲 Ikon" if self.view_mode.get() == "detail" else "☰ Detail")
        self.update_sel_ui()

    def _show_mode(self):
        if self.cur_mode == "detail":
            self.icon_frame.pack_forget()
            self.detail_frame.pack(fill="both", expand=True)
        else:
            self.detail_frame.pack_forget()
            self.icon_frame.pack(fill="both", expand=True)

    def _fill_list(self):
        searching = bool(self.search_var.get().strip())
        self.lst.configure(displaycolumns=("lokasi", "mtime", "tipe", "ukuran") if searching
                           else ("mtime", "tipe", "ukuran"))
        self._suppress = True
        self.lst.delete(*self.lst.get_children())
        for n, it in enumerate(self.items):
            self.lst.insert("", "end", iid=it["path"], text=f"{it['icon']}  {it['name']}",
                            tags=("even" if n % 2 == 0 else "odd", kind_of(it)),
                            values=(it["loc"], fmt_time(it["mtime"]), type_label(it),
                                    "" if it["dir"] else fmt_size(it["size"])))
        if self.sel:
            self.lst.selection_set(self.sel)
        self._suppress = False

    # -------------------------------------------------------------- Tampilan ikon
    def on_icv_configure(self, ev):
        if ev.width != self._icv_w:
            self._icv_w = ev.width
            if self.cur_mode == "icon":
                self._draw_icons()

    def _draw_icons(self):
        c, t = self.icv, self.T
        w = max(c.winfo_width(), self.ICON_W)
        self._cols = max(1, w // self.ICON_W)
        c.delete("all")
        W, H = self.ICON_W, self.ICON_H
        for i, it in enumerate(self.items):
            x0, y0 = (i % self._cols) * W, (i // self._cols) * H
            selected = it["path"] in self.sel
            c.create_rectangle(x0 + 4, y0 + 4, x0 + W - 4, y0 + H - 4,
                               fill=t["sel_bg"] if selected else t["surface"],
                               outline=t["accent"] if selected else t["surface"], width=2 if selected else 1)
            pastel = mix_color(KIND_COLORS[kind_of(it)], t["surface"], 0.22)
            cx, cy = x0 + W // 2, y0 + 34
            c.create_oval(cx - 27, cy - 27, cx + 27, cy + 27, fill=pastel, outline="")
            c.create_text(cx, cy, text=it["icon"], font=("Segoe UI Emoji", 24))
            name = it["name"] if len(it["name"]) <= 24 else it["name"][:22] + "…"
            c.create_text(cx, y0 + 66, text=name, width=W - 14, anchor="n", fill=t["fg"],
                          font=("Segoe UI", 9, "bold" if it["dir"] else "normal"), justify="center")
        rows = math.ceil(len(self.items) / self._cols)
        c.configure(scrollregion=(0, 0, w, max(rows * H + 8, c.winfo_height())))

    def _icon_index_at(self, x, y, root=False):
        if root:
            x, y = x - self.icv.winfo_rootx(), y - self.icv.winfo_rooty()
        x, y = self.icv.canvasx(x), self.icv.canvasy(y)
        if x < 0 or y < 0:
            return None
        col, row = int(x // self.ICON_W), int(y // self.ICON_H)
        if col >= self._cols:
            return None
        i = row * self._cols + col
        return i if 0 <= i < len(self.items) else None

    def ic_press(self, ev):
        self.icv.focus_set()
        i = self._icon_index_at(ev.x, ev.y)
        ctrl, shift = bool(ev.state & 0x4), bool(ev.state & 0x1)
        self.drag = None
        if i is None:
            if not (ctrl or shift):
                self.set_selection([])
            return
        path = self.items[i]["path"]
        if ctrl:
            sel = list(self.sel)
            if path in sel:
                sel.remove(path)
            else:
                sel.append(path)
            self.set_selection(sel)
        elif shift:
            lo, hi = sorted((min(self.anchor, len(self.items) - 1), i))
            self.set_selection([self.items[k]["path"] for k in range(lo, hi + 1)])
        elif path not in self.sel:
            self.set_selection([path])
        if not shift:
            self.anchor = i
        self.drag = {"path": path, "x": ev.x_root, "y": ev.y_root, "moved": False, "multi": ctrl or shift}

    def ic_motion(self, ev):
        d = self.drag
        if d and abs(ev.x_root - d["x"]) + abs(ev.y_root - d["y"]) > 8:
            d["moved"] = True
            self.icv.config(cursor="hand2")

    def ic_release(self, ev):
        d, self.drag = self.drag, None
        self.icv.config(cursor="")
        if not d:
            return
        if d["moved"]:
            self.drop(list(self.sel), ev.x_root, ev.y_root)
        elif not d["multi"] and len(self.sel) > 1 and d["path"] in self.sel:
            self.set_selection([d["path"]])

    def ic_double(self, ev):
        i = self._icon_index_at(ev.x, ev.y)
        if i is not None:
            self.open_path(self.items[i]["path"])

    def on_ic_right(self, ev):
        i = self._icon_index_at(ev.x, ev.y)
        if i is not None:
            if self.items[i]["path"] not in self.sel:
                self.set_selection([self.items[i]["path"]])
            self._popup(self.menu_item, ev)
        else:
            self.set_selection([])
            self._popup(self.menu_bg, ev)

    # -------------------------------------------------------------- Tampilan detail
    def on_lst_select(self, _):
        if self._suppress:
            return
        new = list(self.lst.selection())
        if set(new) == set(self.sel):
            return
        self.sel = new
        self.update_sel_ui()

    def on_lst_double(self, ev):
        if self.lst.identify_region(ev.x, ev.y) in ("tree", "cell"):
            row = self.lst.identify_row(ev.y)
            if row:
                self.open_path(row)

    def on_lst_right(self, ev):
        row = self.lst.identify_row(ev.y)
        if row:
            if row not in self.lst.selection():
                self.set_selection([row])
            self._popup(self.menu_item, ev)
        else:
            self.set_selection([])
            self._popup(self.menu_bg, ev)

    def lst_press(self, ev):
        row = self.lst.identify_row(ev.y) if self.lst.identify_region(ev.x, ev.y) in ("tree", "cell") else ""
        self.drag = ({"row": row, "x": ev.x_root, "y": ev.y_root, "moved": False,
                      "sel": list(self.lst.selection())} if row else None)

    def lst_motion(self, ev):
        d = self.drag
        if d and abs(ev.x_root - d["x"]) + abs(ev.y_root - d["y"]) > 8:
            d["moved"] = True
            self.lst.config(cursor="hand2")

    def lst_release(self, ev):
        d, self.drag = self.drag, None
        self.lst.config(cursor="")
        if d and d["moved"]:
            srcs = d["sel"] if d["row"] in d["sel"] else [d["row"]]
            self.drop(srcs, ev.x_root, ev.y_root)

    def _popup(self, menu, ev):
        try:
            menu.tk_popup(ev.x_root, ev.y_root)
        finally:
            menu.grab_release()

    # -------------------------------------------------------------- Seret & lepas
    def drop_target(self, xr, yr):
        w = self.winfo_containing(xr, yr)
        if w is self.tree:
            return self.tree.identify_row(yr - self.tree.winfo_rooty()) or None
        if w is self.lst:
            row = self.lst.identify_row(yr - self.lst.winfo_rooty())
            it = self.item_map.get(row)
            return row if it and it["dir"] else None
        if w is self.icv:
            i = self._icon_index_at(xr, yr, root=True)
            if i is not None and self.items[i]["dir"]:
                return self.items[i]["path"]
        return None

    def drop(self, srcs, xr, yr):
        target = self.drop_target(xr, yr)
        if target:
            self.move_into(srcs, target)

    def move_into(self, srcs, target):
        if not self._ok():
            return
        n = 0
        for s in srcs:
            if s == target or parent_of(s) == target:
                continue
            if not self.run(self.v.move, s, target):
                break
            n += 1
        if n:
            self.sel = []
            self.refresh()
            self.say(f"{n} item dipindahkan ke {target}")

    # ==================================================================== Pilihan
    def set_selection(self, paths):
        self.sel = [p for p in paths if p in self.item_map]
        if self.cur_mode == "detail":
            self._suppress = True
            cur = self.lst.selection()
            if cur:
                self.lst.selection_remove(cur)
            if self.sel:
                self.lst.selection_set(self.sel)
                self.lst.see(self.sel[0])
            self._suppress = False
        else:
            self._draw_icons()
        self.update_sel_ui()

    def select_all(self):
        self.set_selection([i["path"] for i in self.items])

    def _item_blocks(self, it):
        ino = self.v.read_inode(it["inum"])
        blocks = list(self.v.data_blocks(ino))
        if ino["indirect"]:
            blocks.append(ino["indirect"])
        return blocks

    def update_sel_ui(self):
        sel_items = [self.item_map[p] for p in self.sel if p in self.item_map]
        total = sum(i["size"] for i in sel_items if not i["dir"])
        if sel_items:
            self.st_mid.set(f"{len(sel_items)} item dipilih" + (f"  ({fmt_size(total)})" if total else ""))
        else:
            self.st_mid.set("")
        try:
            self._update_details(sel_items)
            self._update_blocks(sel_items)
        except VFSError:
            pass

    def _set_preview(self, text):
        self.preview.config(state="normal")
        self.preview.delete("1.0", "end")
        self.preview.insert("1.0", text)
        self.preview.config(state="disabled")

    def _update_details(self, sel_items):
        if len(sel_items) == 1:
            it = sel_items[0]
            nblk = len(self._item_blocks(it))
            self.d_icon.config(text=it["icon"])
            self.d_name.config(text=it["name"])
            self.d_type.config(text=type_label(it))
            size_txt = (f"{len(self.v.dir_read(it['inum']))} item di dalamnya" if it["dir"]
                        else f"{it['size']} byte ({fmt_size(it['size'])})")
            self.d_info.config(text=(f"Lokasi : {it['loc']}\nUkuran : {size_txt}\n"
                                     f"Inode  : #{it['inum']}\nBlok   : {nblk} blok\n"
                                     f"Dibuat : {fmt_time(it['ctime'])}\nDiubah : {fmt_time(it['mtime'])}"))
            if it["dir"]:
                names = [("📁 " if self.v.read_inode(c)["type"] == T_DIR else "📄 ") + n
                         for n, c in self.v.dir_read(it["inum"])]
                self._set_preview("\n".join(names[:12]) + ("\n..." if len(names) > 12 else "") if names
                                  else "(folder kosong)")
            elif it["size"] > 65536:
                self._set_preview("(file besar, pratinjau tidak ditampilkan)")
            else:
                data = self.v.read_data(it["inum"])
                if b"\0" in data:
                    self._set_preview("(file biner)")
                else:
                    txt = data.decode("utf-8", "replace")
                    self._set_preview(txt[:1500] + ("\n..." if len(txt) > 1500 else "") if txt else "(file kosong)")
        elif len(sel_items) > 1:
            blocks = set()
            for it in sel_items:
                blocks.update(self._item_blocks(it))
            self.d_icon.config(text="🗂")
            self.d_name.config(text=f"{len(sel_items)} item dipilih")
            self.d_type.config(text="Pilihan ganda")
            self.d_info.config(text=f"Total ukuran : {fmt_size(sum(i['size'] for i in sel_items if not i['dir']))}\n"
                                    f"Total blok   : {len(blocks)}")
            self._set_preview("")
        else:
            cwd_name = self.v.cwd[-1] if self.v.cwd else "Disk VFS (root)"
            self.d_icon.config(text="📁")
            self.d_name.config(text=cwd_name)
            self.d_type.config(text="Folder saat ini")
            self.d_info.config(text=f"Lokasi : {self.v.cwd_str()}\nIsi    : {len(self.items)} item")
            self._set_preview("Pilih file atau folder untuk melihat detail dan pratinjau.")

    # ==================================================================== Peta blok
    def _block_color(self, b):
        v, t = self.v, self.T
        if b < v.data_start:
            return t["map_meta"]
        if b in self.sel_blocks:
            return t["map_sel"]
        return t["map_used"] if v._bit_get(v.bbm, b) else t["map_free"]

    def _draw_map(self):
        c = self.map
        c.delete("all")
        self.rects = []
        total = self.v.total_blocks
        cols = int(math.sqrt(total * self.MAP_W / self.MAP_H)) + 1
        rows = math.ceil(total / cols)
        cell = max(1, int(min(self.MAP_W / cols, self.MAP_H / rows)))
        c.config(width=cols * cell, height=rows * cell)
        gap = 1 if cell > 2 else 0
        for b in range(total):
            x, y = (b % cols) * cell, (b // cols) * cell
            self.rects.append(c.create_rectangle(x, y, x + cell - gap, y + cell - gap,
                                                 fill=self._block_color(b), outline=""))

    def _update_blocks(self, sel_items):
        blocks = set()
        for it in sel_items:
            blocks.update(self._item_blocks(it))
        old, self.sel_blocks = self.sel_blocks, blocks
        for b in old | blocks:
            if b < len(self.rects):
                self.map.itemconfig(self.rects[b], fill=self._block_color(b))

    # ================================================================== Navigasi
    def navigate(self, parts, push=True):
        if not self._ok():
            return
        try:
            inum = self.v.resolve_parts(parts)
            if self.v.read_inode(inum)["type"] != T_DIR:
                raise VFSError("bukan folder")
        except VFSError as e:
            messagebox.showerror("Error", str(e))
            return
        if push and parts != self.v.cwd:
            self.hist = self.hist[:self.hpos + 1] + [list(parts)]
            self.hpos = len(self.hist) - 1
        self.v.cwd = list(parts)
        self.sel = []
        self._no_search_cb = True
        self.search_var.set("")
        self._no_search_cb = False
        self.refresh()

    def on_tree_select(self, _):
        if self._suppress_tree:
            return
        sel = self.tree.selection()
        if sel:
            parts = [s for s in sel[0].split("/") if s]
            if parts != self.v.cwd:
                self.navigate(parts)

    def go_back(self):
        if self.hpos > 0:
            self.hpos -= 1
            self.navigate(self.hist[self.hpos], push=False)

    def go_forward(self):
        if self.hpos < len(self.hist) - 1:
            self.hpos += 1
            self.navigate(self.hist[self.hpos], push=False)

    def go_up(self):
        if self.v.mounted and self.v.cwd:
            self.navigate(self.v.cwd[:-1])

    def go_address(self, _):
        if self._ok():
            self.navigate(self.v.abspath(self.addr_var.get().strip() or "/"))

    def on_search(self, *_):
        if not self._no_search_cb and self.v.mounted:
            self.refresh_content()

    def clear_search(self):
        self.search_var.set("")

    def toggle_view(self):
        self.view_mode.set("icon" if self.view_mode.get() == "detail" else "detail")
        self.refresh_content()

    def toggle_detail_btn(self):
        self.show_detail.set(not self.show_detail.get())
        self.toggle_detail()

    def toggle_detail(self):
        shown = str(self.right) in [str(p) for p in self.pw.panes()]
        if self.show_detail.get() and not shown:
            self.pw.add(self.right, weight=0)
        elif not self.show_detail.get() and shown:
            self.pw.forget(self.right)

    def open_path(self, path):
        it = self.item_map.get(path)
        if not it:
            return
        if it["dir"]:
            self.navigate([s for s in path.split("/") if s])
        else:
            self.open_editor(path)

    def open_selected(self):
        if self.sel:
            self.open_path(self.sel[0])

    # ==================================================================== Editor
    def open_editor(self, path):
        try:
            data = self.v.read(path)
        except VFSError as e:
            messagebox.showerror("Error", str(e))
            return
        if b"\0" in data:
            messagebox.showinfo("File biner", "File ini berisi data biner. Gunakan Export untuk membukanya di Windows.")
            return
        win = tk.Toplevel(self)
        win.title(f"Edit: {path}")
        win.geometry("720x520")
        top = ttk.Frame(win, padding=6)
        top.pack(fill="x")
        txt = tk.Text(win, wrap="word", undo=True, font=("Consolas", 11))
        sb = ttk.Scrollbar(win, orient="vertical", command=txt.yview)
        txt.configure(yscrollcommand=sb.set)
        txt.insert("1.0", data.decode("utf-8", "replace"))
        txt.edit_reset()

        def save(*_):
            content = txt.get("1.0", "end-1c").encode("utf-8")
            if self.run(self.v.write, path, content):
                self.refresh()
                win.title(f"Edit: {path}  (tersimpan, {len(content)} byte)")
            return "break"

        ttk.Button(top, text="💾 Simpan (Ctrl+S)", command=save).pack(side="left")
        ttk.Button(top, text="Tutup", command=win.destroy).pack(side="left", padx=6)
        win.bind("<Control-s>", save)
        sb.pack(side="right", fill="y")
        txt.pack(fill="both", expand=True)
        txt.focus_set()

    # ===================================================================== Aksi
    def do_format(self):
        size = simpledialog.askinteger("Format disk", "Ukuran disk (MB):", initialvalue=10,
                                       minvalue=1, maxvalue=200, parent=self)
        if size is None:
            return
        if self.v.mounted and not messagebox.askyesno(
                "Konfirmasi", "Semua data di disk akan HILANG. Lanjutkan?", icon="warning"):
            return
        try:
            self.v.format(size)
        except VFSError as e:
            messagebox.showerror("Error", str(e))
            return
        self.hist, self.hpos, self.sel = [[]], 0, []
        self.refresh()
        self.say(f"Disk diformat ({size} MB).")

    def do_mkdir(self):
        if not self._ok():
            return
        name = self._ask_name("Folder baru", "Nama folder:", self.unique_name("Folder baru"))
        if name:
            path = pjoin(self.v.cwd_str(), name)
            if self.run(self.v.mkdir, path):
                self.refresh()
                self.set_selection([path])

    def do_newfile(self):
        if not self._ok():
            return
        name = self._ask_name("File baru", "Nama file:", self.unique_name("File baru", ".txt"))
        if name:
            path = pjoin(self.v.cwd_str(), name)
            if self.run(self.v.create, path):
                self.refresh()
                self.set_selection([path])
                self.open_editor(path)

    def do_delete(self):
        if not self._ok() or not self.sel:
            return
        names = [p.rsplit("/", 1)[-1] for p in self.sel]
        if not messagebox.askyesno("Hapus", f"Hapus {len(names)} item secara permanen?\n\n"
                                   + "\n".join(names[:8]) + ("\n..." if len(names) > 8 else ""),
                                   icon="warning"):
            return
        for p in list(self.sel):
            if not self.run(self.v.remove, p, True):
                break
        self.sel = []
        self.refresh()
        self.say(f"{len(names)} item dihapus.")

    def do_rename(self):
        if not self._ok() or len(self.sel) != 1:
            return
        old = self.sel[0]
        old_name = old.rsplit("/", 1)[-1]
        new = self._ask_name("Rename", "Nama baru:", old_name)
        if not new or new == old_name:
            return
        par = parent_of(old)
        if self.v.dir_lookup(self.v.resolve_parts([s for s in par.split("/") if s]), new) is not None:
            messagebox.showerror("Error", f"'{new}' sudah ada.")
            return
        newpath = pjoin(par, new)
        if self.run(self.v.move, old, newpath):
            self.refresh()
            self.set_selection([newpath])

    def do_copy(self):
        if self.sel:
            self.clip = ("copy", list(self.sel))
            self.say(f"{len(self.sel)} item disalin.")

    def do_cut(self):
        if self.sel:
            self.clip = ("cut", list(self.sel))
            self.say(f"{len(self.sel)} item dipotong.")

    def do_paste(self):
        if not self._ok() or not self.clip:
            return
        mode, srcs = self.clip
        base = self.v.cwd_str()
        names = {n for n, _ in self.v.dir_read(self.v.resolve("."))}
        done = 0
        for src in srcs:
            name = src.rsplit("/", 1)[-1]
            if mode == "copy":
                cand, i = name, 1
                while cand in names:
                    cand = f"{name} - Salinan" + (f" ({i})" if i > 1 else "")
                    i += 1
                names.add(cand)
                ok = self.run(self.v.copy, src, pjoin(base, cand), True)
            else:
                if parent_of(src) == base:
                    continue
                ok = self.run(self.v.move, src, pjoin(base, name))
            if not ok:
                break
            done += 1
        if mode == "cut":
            self.clip = None
        self.refresh()
        self.say(f"{done} item ditempel.")

    def _import_host(self, host, vdir):
        name = os.path.basename(host.rstrip("\\/"))
        target = pjoin(vdir, name)
        if os.path.isdir(host):
            if self.v.dir_lookup(self.v.resolve(vdir), name) is None:
                self.v.mkdir(target)
            for f in sorted(os.listdir(host)):
                self._import_host(os.path.join(host, f), target)
        else:
            with open(host, "rb") as fh:
                self.v.write(target, fh.read())

    def do_import(self):
        if not self._ok():
            return
        files = filedialog.askopenfilenames(title="Pilih file dari Windows")
        n = 0
        for f in files:
            name = os.path.basename(f)
            if self.v.dir_lookup(self.v.resolve("."), name) is not None and not messagebox.askyesno(
                    "Timpa?", f"'{name}' sudah ada. Timpa?"):
                continue
            if self.run(self._import_host, f, self.v.cwd_str()):
                n += 1
        self.refresh()
        if files:
            self.say(f"{n} file diimpor.")

    def do_import_folder(self):
        if not self._ok():
            return
        d = filedialog.askdirectory(title="Pilih folder dari Windows")
        if d and self.run(self._import_host, d, self.v.cwd_str()):
            self.refresh()
            self.say("Folder diimpor.")

    def _export_tree(self, vpath, host):
        it_dir = self.v.read_inode(self.v.resolve(vpath))["type"] == T_DIR
        if it_dir:
            os.makedirs(host, exist_ok=True)
            for name, _, _ in self.v.listdir(vpath):
                self._export_tree(pjoin(vpath, name), os.path.join(host, name))
        else:
            with open(host, "wb") as fh:
                fh.write(self.v.read(vpath))

    def do_export(self):
        if not self._ok():
            return
        if not self.sel:
            messagebox.showinfo("Export", "Pilih file/folder yang ingin dikeluarkan.")
            return
        try:
            first = self.item_map[self.sel[0]]
            if len(self.sel) == 1 and not first["dir"]:
                dest = filedialog.asksaveasfilename(initialfile=first["name"], title="Simpan ke Windows")
                if not dest:
                    return
                self._export_tree(first["path"], dest)
            else:
                d = filedialog.askdirectory(title="Pilih folder tujuan di Windows")
                if not d:
                    return
                for p in self.sel:
                    self._export_tree(p, os.path.join(d, p.rsplit("/", 1)[-1]))
            self.say("Export selesai.")
        except (VFSError, OSError) as e:
            messagebox.showerror("Error", str(e))

    def show_help(self):
        messagebox.showinfo("Cara pakai", (
            "• Klik dua kali folder untuk membuka, file untuk mengedit.\n"
            "• Seret file/folder ke folder lain (daftar atau sidebar) untuk memindahkan.\n"
            "• Klik kanan untuk menu cepat. Klik judul kolom untuk mengurutkan.\n"
            "• Kotak Cari mencari nama sampai ke subfolder.\n\n"
            "Pintasan: Del=hapus, F2=rename, Ctrl+C/X/V=salin/potong/tempel,\n"
            "Ctrl+A=pilih semua, Ctrl+Shift+N=folder baru, Ctrl+F=cari,\n"
            "Backspace=naik, Alt+←/→=mundur/maju, F5=refresh.\n\n"
            "Peta Blok: kotak biru = blok terpakai, oranye = blok milik item yang dipilih."))


def main():
    try:  # tampilan tajam di Windows high-DPI
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    ap = argparse.ArgumentParser(description="VFS File Manager")
    ap.add_argument("--disk", default="disk.vfs", help="nama file disk (default: disk.vfs)")
    ap.add_argument("--size", type=float, default=10, help="ukuran MB jika membuat disk baru")
    ap.add_argument("--tema", default="Ocean", choices=list(THEMES), help="tema warna awal")
    a = ap.parse_args()
    FileManager(a.disk, a.size, a.tema).mainloop()


if __name__ == "__main__":
    main()