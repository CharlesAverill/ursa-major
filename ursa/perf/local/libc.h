/* The C library's memset and memcpy, in C, so that they can be inlined.  The
   user's code is unchanged: this is put before it (local.py extra). */
void *memset(void *s, int c, unsigned long n)
{ unsigned char *p = s; for (unsigned long i = 0; i < n; i++) p[i] = c; return s; }
void *memcpy(void *d, const void *s, unsigned long n)
{ unsigned char *p = d; const unsigned char *q = s; for (unsigned long i = 0; i < n; i++) p[i] = q[i]; return d; }
