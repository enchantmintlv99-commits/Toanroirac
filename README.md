## Chạy tại máy tính (không cần cài thư viện web)

Cài Python 3.10 trở lên, giải nén ZIP.
- Windows: nhấp đúp `start.bat` hoặc mở CMD tại thư mục gốc, chạy `python app.py`, rồi mở địa chỉ được in ra trong CMD.
- macOS/Linux: chạy `python3 app.py`.
- Để thử đúng bản GitHub Pages: mở CMD **trong thư mục docs**, chạy `python -m http.server 8000 --bind 127.0.0.1`. Mở http://localhost:8000 trên trình duyệt cùng máy. Giữ CMD mở. Cần Internet để tải Pyodide. Không mở trực tiếp index.html bằng đường dẫn file:///.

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


