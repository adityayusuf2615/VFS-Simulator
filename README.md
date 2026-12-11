# VFS Simulator

Virtual File System (VFS) buatan sendiri. Seluruh sistem file tersimpan dalam satu berkas `disk.vfs` (default 10 MB) dan dikelola lewat aplikasi file manager berbasis GUI.

## Fitur

- Format disk, buat folder, buat/isi/baca file
- Lihat isi folder, hapus file/folder
- Salin, potong, pindah, dan ganti nama
- Info disk: sisa ruang, jumlah Inode terpakai, ukuran blok
- Import/export file antara Windows dan VFS
- Peta blok disk dan tema warna

## Cara Menjalankan

Butuh Python 3 (tkinter sudah termasuk).

```
git clone https://github.com/adityayusuf2615/VFS-Simulator.git
cd VFS-Simulator
python vfs_manager.py
```

Pilih **Yes** saat diminta membuat disk baru. Berkas `disk.vfs` akan dibuat otomatis.

Opsi tambahan: `--disk disk.vfs`, `--size 10` (MB), `--tema Ocean|Sunset|Forest|Gelap`.

## Struktur Disk

Blok berukuran 4096 byte dengan susunan:

```
Superblock | Inode Bitmap | Block Bitmap | Inode Table | Data Blocks
```

Setiap Inode berukuran 64 byte (10 pointer langsung + 1 pointer tidak langsung).

## Batasan

- Ukuran maksimum satu file sekitar 4 MB
- Panjang nama maksimum 59 byte
