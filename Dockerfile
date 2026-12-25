FROM python:3.12-slim
WORKDIR /app
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt
COPY app.py logic.py discrete.py checker.py lean_export.py test_logic.py ./
COPY static ./static
ENV PORT=8000
EXPOSE 8000
CMD ["sh","-c","gunicorn --bind 0.0.0.0:$PORT --workers 2 --threads 2 --timeout 60 app:application"]
