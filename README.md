# LogicLab Python V4 — Toán rời rạc VJU

Phiên bản cập nhật theo mục lục và nội dung Chương 1, tr. 18–61, giáo trình *Toán rời rạc* của TS. Phạm Văn Khánh, Trường Đại học Việt Nhật. Số trang là số trang in trong mục lục, không phải chỉ số trang bộ đọc Word.

## Chạy tại máy tính (không cần cài thư viện web)

Cài Python 3.10 trở lên, giải nén ZIP.
- Windows: nhấp đúp `start.bat` hoặc mở CMD tại thư mục gốc, chạy `python app.py`, rồi mở địa chỉ được in ra trong CMD.
- macOS/Linux: chạy `python3 app.py`.
- Để thử đúng bản GitHub Pages: mở CMD **trong thư mục docs**, chạy `python -m http.server 8000 --bind 127.0.0.1`. Mở http://localhost:8000 trên trình duyệt cùng máy. Giữ CMD mở. Cần Internet để tải Pyodide. Không mở trực tiếp index.html bằng đường dẫn file:///.

## Công khai bằng GitHub Pages (miễn phí)

1. Tạo repository Public; giải nén và upload tất cả nội dung, giữ nguyên thư mục docs, python, static, v.v.
2. Kiểm tra docs/index.html và docs/.nojekyll. Nếu GitHub bỏ qua tệp ẩn, tạo riêng docs/.nojekyll (trống) và .gitignore ở gốc.
3. Settings > Pages > Deploy from a branch > main > /docs > Save.
4. Mở đường link tại Your site is live at. Không bắt buộc custom domain.
5. Nếu đã upload V3, thay nội dung các tệp thay đổi, không tạo thư mục V4 lồng trong repository.

## Phạm vi

- 1.1: sáu phép toán, thứ tự ưu tiên Bảng 1.3 (∨ và ⊕ cùng mức), cây cú pháp và bảng chân lý, bit.
- 1.2: 10 nhóm luật Bảng 1.5, 14 luật Bảng 1.6; CNF/DNF, SAT, Tseitin, xuất chứng minh Lean.
- 1.3: mô hình vị từ hữu hạn, lượng từ ∀, ∃, ∃!, phủ định và tra cứu Bảng 1.7, 1.10.
- 1.4: suy diễn, ngụy biện, bác bỏ phân giải.
- 1.5: phép toán tập hợp, bảng thuộc, tích, lũy thừa, bitset.
- 1.6: quan hệ, ma trận, Warshall, phân hoạch, Hasse, cận, Union–Find (nén đường đi, hợp theo hạng) và Kahn (sắp xếp tôpô).

## Kiểm thử

`python test_logic.py`: bộ kiểm thử nhỏ, bao gồm các luật và 512 đồ thị ba đỉnh, kiểm tra độc lập Union–Find, Kahn.
`python test_logic.py --all4`: vét cạn mọi hàm Boolean bốn biến, có thể lâu.
`python benchmark.py --help`: thực nghiệm theo yêu cầu N2–N4.

Chưa xác nhận N1 (200 lời giải qua trình biên dịch Lean 4), N2 (toàn bộ SATLIB và ngưỡng thời gian), N3/N4 trên toàn bộ bộ thử nghiệm yêu cầu, hoặc N5 (khảo sát 30 người học). Nghiệm thu cần đo trên dữ liệu và môi trường thật. Công thức quá lớn có thể vượt giới hạn tài nguyên; UNKNOWN không phải UNSAT.
