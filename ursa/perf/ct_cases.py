"""Functions of real cryptographic code, for ct_study.py: labels, public
parameters, and how a test calls them.

Every label was written before the check was run on the function.

label  ct      constant time by design: its documentation says so, or names
               the function as the constant-time variant
       public  it branches on something that its documentation or its use
               declares public (a rejection, a verdict); all inputs are
               marked secret here, so it must not be accepted
       var     known not to be constant time in its inputs
view   what a reading of the C source finds, with the public inputs of this
       table: "clean" (no branch on a secret, no secret index), or "branch",
       "index"; "div" is a division with a secret operand and nothing else
why    where the label is from
pub    the public parameters, as for -fhw-constant-time.  Everything else is
       secret, and so is all memory: "mem" says what is public in memory,
       and "decl" declares it (the option mem=).
call   the call in the test; B0 to B7 are buffers of 8 KB, filled with
       random bytes before each call, and R64() is a random number
init   what has to be public or valid in the buffers for this call
"""

MONO = "Monocypher intro(3): no flow from secrets to timings"
BEAR = "BearSSL: constant-time by its header (inner.h, bearssl_*.h)"
KYB = "reference ML-KEM: written without secret branches and indices"
DIL = "reference ML-DSA: written without secret branches and indices"
README = "crypto-algorithms README: no resistance to side-channel attacks"

CASES = []


def group(root, srcs, flags=""):
    def add(name, fn, pub, call, label="ct", view="clean", why=None, init="", mem="", srcs=srcs, flags=flags, pre="", decl=""):
        CASES.append(dict(name=name, root=root, srcs=srcs.split(), flags=flags.split(), fn=fn, pub=pub, call=call,
                          label=label, view=view, why=why or DEFAULT[root], init=init, mem=mem, pre=pre, decl=decl))
    return add


DEFAULT = {"monocypher": MONO, "bearssl": BEAR, "kyber": KYB, "kyber-old": KYB, "dilithium": DIL}

# ---- Monocypher
m = group("monocypher", "src/monocypher.c", "-fstruct-passing")
CC = "a pointer to a constant, in a global that is not const"
m("mono/verify16", "crypto_verify16", "a,b", "crypto_verify16(B0,B1)")
m("mono/verify32", "crypto_verify32", "a,b", "crypto_verify32(B0,B1)")
m("mono/verify64", "crypto_verify64", "a,b", "crypto_verify64(B0,B1)")
m("mono/wipe", "crypto_wipe", "secret,size", "crypto_wipe(B0,100)")
m("mono/chacha20_h", "crypto_chacha20_h", "out,key,in", "crypto_chacha20_h(B0,B1,B2)", mem=CC, decl="&chacha20_constant")
m("mono/chacha20_djb", "crypto_chacha20_djb", "cipher_text,plain_text,text_size,key,nonce,ctr", "crypto_chacha20_djb(B0,B1,150,B2,B3,1)", mem=CC, decl="&chacha20_constant")
m("mono/poly1305", "crypto_poly1305", "mac,message,message_size,key", "crypto_poly1305(B0,B1,100,B2)")
m("mono/blake2b", "crypto_blake2b", "hash,hash_size,msg,msg_size", "crypto_blake2b(B0,64,B1,200)")
m("mono/fe_cswap", "fe_cswap", "f,g", "fe_cswap((i32*)B0,(i32*)B1,R64()&1)")
m("mono/fe_mul", "fe_mul", "h,f,g", "fe_mul((i32*)B0,(i32*)B1,(i32*)B2)")
m("mono/fe_tobytes", "fe_tobytes", "s,h", "fe_tobytes(B0,(i32*)B1)")
m("mono/fe_invert", "fe_invert", "out,x", "fe_invert((i32*)B0,(i32*)B1)")
m("mono/eddsa_reduce", "crypto_eddsa_reduce", "reduced,expanded", "crypto_eddsa_reduce(B0,B1)")
m("mono/eddsa_mul_add", "crypto_eddsa_mul_add", "1,2,3,4", "crypto_eddsa_mul_add(B0,B1,B2,B3)")
m("mono/scalarmult", "scalarmult", "q,scalar,p,nb_bits", "scalarmult(B0,B1,B2,255)")
m("mono/x25519", "crypto_x25519", "1,2,3", "crypto_x25519(B0,B1,B2)")
m("mono/scalarbase", "crypto_eddsa_scalarbase", "point,scalar", "crypto_eddsa_scalarbase(B0,B1)")
m("mono/elligator_map", "crypto_elligator_map", "curve,hidden", "crypto_elligator_map(B0,B1)")
m("mono/aead_lock", "crypto_aead_lock", "1,2,3,4,5,6,7,8", "crypto_aead_lock(B0,B1,B2,B3,B4,20,B5,100)")
m("mono/aead_unlock", "crypto_aead_unlock", "1,2,3,4,5,6,7,8", "crypto_aead_unlock(B0,B1,B2,B3,B4,20,B5,100)", "public", "branch",
  "it stops at a wrong tag, and returns that")
m("mono/elligator_rev", "crypto_elligator_rev", "1,2", "crypto_elligator_rev(B0,B1,R64())", "public", "branch",
  "comment: the only variable time bit, how many tries it took")
m("mono/frombytes_vartime", "ge_frombytes_neg_vartime", "h,s", "ge_frombytes_neg_vartime((ge*)B0,B1)", "var", "branch",
  "its name; comment: Variable time! Inputs must not be secret!")
m("mono/check_equation", "crypto_eddsa_check_equation", "1,2,3", "crypto_eddsa_check_equation(B0,B1,B2)", "var", "branch",
  "comment: Variable time! Inputs must not be secret!")

# ---- BearSSL
BF = "-DBR_AES_X86NI=0 -DBR_SSE2=0 -DBR_RDRAND=0 -DBR_INT128=0 -DBR_UMUL128=0 -DBR_USE_URANDOM=0 -DBR_USE_GETENTROPY=0 -DBR_64=0"
b = group("bearssl", "", BF)
def bi(*fs): return " ".join("src/int/%s.c" % f for f in fs)
LEN = "bit length in word 0 of the numbers"
I31 = "W32(B0)[0]=W32(B1)[0]=W32(B2)[0]=W32(B3)[0]=264; W32(B2)[1]|=1; W32(B2)[9]=(W32(B2)[9]&255)|128;"
b("bear/i31_add", "br_i31_add", "a,b", "br_i31_add(W32(B0),W32(B1),R64()&1)", srcs=bi("i31_add"), init=I31, decl="a", mem=LEN)
b("bear/i31_iszero", "br_i31_iszero", "x", "br_i31_iszero(W32(B0))", srcs=bi("i31_iszero"), init=I31, decl="x", mem=LEN)
b("bear/i31_bit_length", "br_i31_bit_length", "x,xlen", "br_i31_bit_length(W32(B0),9)", srcs=bi("i31_bitlen"))
b("bear/i31_muladd_small", "br_i31_muladd_small", "x,m", "br_i31_muladd_small(W32(B0),R64(),W32(B2))",
  srcs=bi("i31_add", "i31_sub", "i32_div32", "i31_muladd"), init=I31, decl="m,x", mem=LEN)
b("bear/i31_montymul", "br_i31_montymul", "d,x,y,m,m0i", "br_i31_montymul(W32(B4),W32(B0),W32(B1),W32(B2),12345)", srcs=bi("i31_sub", "i31_montmul"), init=I31, decl="m,x,y,d", mem=LEN)
b("bear/i15_montymul", "br_i15_montymul", "d,x,y,m,m0i", "br_i15_montymul(H16(B4),H16(B0),H16(B1),H16(B2),12345)", srcs=bi("i15_sub", "i15_montmul"),
  init="H16(B0)[0]=H16(B1)[0]=H16(B2)[0]=264;", decl="m,x,y,d", mem=LEN)
b("bear/i31_decode_mod", "br_i31_decode_mod", "x,src,len,m", "br_i31_decode_mod(W32(B0),B1,32,W32(B2))", srcs=bi("i31_decmod"), init=I31, decl="m", mem=LEN)
b("bear/i31_modpow", "br_i31_modpow", "x,e,elen,m,m0i,t1,t2", "br_i31_modpow(W32(B0),B1,2,W32(B2),12345,W32(B4),W32(B5))",
  srcs="src/codec/ccopy.c " + bi("i31_add", "i31_sub", "i32_div32", "i31_muladd", "i31_tmont", "i31_montmul", "i31_modpow"), init=I31, decl="m,x,t1,t2", mem=LEN)
b("bear/divrem", "br_divrem", "r", "br_divrem(R64(),R64(),R64(),W32(B0))", srcs=bi("i32_div32"), why="inner.h: Constant-time division")
b("bear/ccopy", "br_ccopy", "dst,src,len", "br_ccopy(R64()&1,B0,B1,40)", srcs="src/codec/ccopy.c")
AESCT = "src/symcipher/aes_ct.c src/symcipher/aes_ct_enc.c"
b("bear/aes_ct_sbox", "br_aes_ct_bitslice_Sbox", "q", "br_aes_ct_bitslice_Sbox(W32(B0))", srcs=AESCT)
b("bear/aes_ct_encrypt", "br_aes_ct_bitslice_encrypt", "num_rounds,skey,q", "br_aes_ct_bitslice_encrypt(10,W32(B0),W32(B1))", srcs=AESCT)
b("bear/aes_ct_decrypt", "br_aes_ct_bitslice_decrypt", "num_rounds,skey,q", "br_aes_ct_bitslice_decrypt(10,W32(B0),W32(B1))",
  srcs="src/symcipher/aes_ct.c src/symcipher/aes_ct_dec.c")
b("bear/aes_ct_keysched", "br_aes_ct_keysched", "comp_skey,key,key_len", "br_aes_ct_keysched(W32(B0),B1,16)", srcs="src/codec/dec32le.c src/symcipher/aes_ct.c")
b("bear/aes_ct64_encrypt", "br_aes_ct64_bitslice_encrypt", "num_rounds,skey,q", "br_aes_ct64_bitslice_encrypt(10,(uint64_t*)B0,(uint64_t*)B1)",
  srcs="src/symcipher/aes_ct64.c src/symcipher/aes_ct64_enc.c")
b("bear/aes_ct_ctr_run", "br_aes_ct_ctr_run", "ctx,iv,cc,data,len", "br_aes_ct_ctr_run((void*)B0,B1,1,B2,48)", srcs=AESCT + " src/symcipher/aes_ct_ctr.c",
  init="((br_aes_ct_ctr_keys*)B0)->num_rounds=10;", decl="ctx+248", mem="number of rounds in the key structure", pre="src/codec/dec32le.c")
b("bear/aes_keysched", "br_aes_keysched", "skey,key,key_len", "br_aes_keysched(W32(B0),B1,16)", "var", "index", "table S-box; used by aes_big and aes_small, not constant-time",
  srcs="src/symcipher/aes_common.c")
b("bear/aes_small_encrypt", "br_aes_small_encrypt", "num_rounds,skey,data", "br_aes_small_encrypt(10,W32(B0),B1)", "var", "index",
  "inner.h: uses a 256-byte table and is NOT constant-time", srcs="src/symcipher/aes_common.c src/symcipher/aes_small_enc.c")
b("bear/aes_big_encrypt", "br_aes_big_encrypt", "num_rounds,skey,data", "br_aes_big_encrypt(10,W32(B0),B1)", "var", "index",
  "inner.h: not constant-time", srcs="src/symcipher/aes_common.c src/symcipher/aes_big_enc.c")
b("bear/des_ct_block", "br_des_ct_process_block", "num_rounds,sk_exp,block", "br_des_ct_process_block(1,W32(B0),B1)", srcs="src/symcipher/des_support.c src/symcipher/des_ct.c")
b("bear/des_tab_block", "br_des_tab_process_block", "num_rounds,skey,block", "br_des_tab_process_block(1,W32(B0),B1)", "var", "index",
  "bearssl_block.h: not constant-time", srcs="src/symcipher/des_support.c src/symcipher/des_tab.c")
b("bear/chacha20_ct", "br_chacha20_ct_run", "key,iv,cc,data,len", "br_chacha20_ct_run(B0,B1,1,B2,100)", srcs="src/symcipher/chacha20_ct.c")
b("bear/poly1305_ctmul", "poly1305_inner", "acc,r,data,len", "poly1305_inner(W32(B0),W32(B1),B2,64)", srcs="src/symcipher/poly1305_ctmul.c")
b("bear/poly1305_run", "br_poly1305_ctmul_run", "1,2,3,4,5,6,7,8,9", "br_poly1305_ctmul_run(B0,B1,B2,64,B3,16,B4,br_chacha20_ct_run,1)",
  srcs="src/symcipher/chacha20_ct.c src/symcipher/poly1305_ctmul.c")
b("bear/ghash_ctmul", "br_ghash_ctmul", "y,h,data,len", "br_ghash_ctmul(B0,B1,B2,40)", srcs="src/hash/ghash_ctmul.c")
b("bear/ghash_ctmul32", "br_ghash_ctmul32", "y,h,data,len", "br_ghash_ctmul32(B0,B1,B2,40)", srcs="src/hash/ghash_ctmul32.c")
b("bear/ghash_ctmul64", "br_ghash_ctmul64", "y,h,data,len", "br_ghash_ctmul64(B0,B1,B2,40)", srcs="src/hash/ghash_ctmul64.c")
b("bear/sha256_round", "br_sha2small_round", "buf,val", "br_sha2small_round(B0,W32(B1))", srcs="src/codec/dec32be.c src/codec/enc32be.c src/hash/sha2small.c")
b("bear/c25519_mul", "api_mul", "G,Glen,kb,kblen,curve", "api_mul(B0,32,B1,32,29)", srcs="src/codec/ccopy.c src/ec/ec_c25519_m31.c")
P256 = "src/codec/ccopy.c " + bi("i31_add", "i31_sub", "i31_decode", "i31_encode") + " src/ec/ec_p256_m31.c"
b("bear/p256_mul", "p256_mul", "P,x,xlen", "p256_mul((p256_jacobian*)B0,B1,2)", srcs=P256)
b("bear/p256_lookup", "lookup_Gwin", "T", "lookup_Gwin((p256_jacobian*)B0,R64()&15)", srcs=P256)
b("bear/rsa_ssl_decrypt", "br_rsa_ssl_decrypt", "core,sk,data,len", "br_rsa_ssl_decrypt(fakecore,(void*)B0,B1,128)", srcs="src/rsa/rsa_ssl_decrypt.c",
  init="((br_rsa_private_key*)B0)->n_bitlen=1024;", decl="sk", mem="modulus length in the key structure",
  why="bearssl_rsa.h: a bad padding must not be told from a good one, in constant time",
  pre="DEF:static uint32_t fakecore(unsigned char*x,const br_rsa_private_key*k){return 1;}")

# ---- OpenSSL 3.6
def o(name, src, fn, pub, call, **k):
    group("openssl", "crypto/" + src)(name, fn, pub, call, **k)
BN = "BN_ULONG* fields of BIGNUM: pointer and size in memory"
BNI = "((BIGNUM*)B0)->d=(void*)B2;((BIGNUM*)B1)->d=(void*)B3;((BIGNUM*)B0)->top=((BIGNUM*)B1)->top=8;((BIGNUM*)B0)->dmax=((BIGNUM*)B1)->dmax=8;"
o("ossl/memcmp", "cpuid.c", "CRYPTO_memcmp", "in_a,in_b,len", "CRYPTO_memcmp(B0,B1,32)", why="CRYPTO_memcmp(3): in an amount of time that depends on len only")
o("ossl/aes_encrypt", "aes/aes_core.c", "AES_encrypt", "in,out,key", "AES_encrypt(B0,B1,(void*)B2)", label="var", view="index",
  why="T-tables, no OPENSSL_AES_CONST_TIME", init="((AES_KEY*)B2)->rounds=10;", decl="key+240", mem="rounds in the key structure")
CASES_CT = ["-DOPENSSL_AES_CONST_TIME"]
group("openssl", "crypto/aes/aes_core.c", "-DOPENSSL_AES_CONST_TIME")("ossl/aes_encrypt_ct", "AES_encrypt", "in,out,key", "AES_encrypt(B0,B1,(void*)B2)",
  why="built with OPENSSL_AES_CONST_TIME", init="((AES_KEY*)B2)->rounds=10;", decl="key+240", mem="rounds in the key structure")
o("ossl/chacha20", "chacha/chacha_enc.c", "ChaCha20_ctr32", "out,inp,len,key,counter", "ChaCha20_ctr32(B0,B1,100,(void*)B2,(void*)B3)",
  why="additions, xors and rotations; no tables")
o("ossl/rc4", "rc4/rc4_enc.c", "RC4", "key,len,indata,outdata", "RC4((void*)B0,24,B1,B2)", label="var", view="index", why="secret permutation in memory",
  init="for(int i=0;i<258;i++)((unsigned*)B0)[i]&=255;")
o("ossl/des_encrypt1", "des/des_enc.c", "DES_encrypt1", "data,ks,enc", "DES_encrypt1((void*)B0,(void*)B1,1)", label="var", view="index", why="S-box tables (DES_SPtrans)")
o("ossl/sm4_encrypt", "sm4/sm4.c", "ossl_sm4_encrypt", "in,out,ks", "ossl_sm4_encrypt(B0,B1,(void*)B2)", label="var", view="index", why="S-box tables")
o("ossl/bn_cmp_words", "bn/bn_lib.c", "bn_cmp_words", "a,b,n", "bn_cmp_words((void*)B0,(void*)B1,4)", label="var", view="branch", why="stops at the first difference",
  init="if(R64()&1)for(int i=8;i<32;i++)B0[i]=B1[i];")
o("ossl/bn_ucmp", "bn/bn_lib.c", "BN_ucmp", "a,b", "BN_ucmp((void*)B0,(void*)B1)", label="var", view="branch", why="stops at the first difference",
  init=BNI + "if(R64()&1)for(int i=8;i<64;i++)B2[i]=B3[i];", decl="a+0..15,b+0..15", mem=BN)
o("ossl/bn_num_bits_word", "bn/bn_lib.c", "BN_num_bits_word", "", "BN_num_bits_word(R64()>>(R64()&63))", why="masks; written so for its use in bn_num_bits_consttime")
o("ossl/bn_consttime_swap", "bn/bn_lib.c", "BN_consttime_swap", "a,b,nwords", "BN_consttime_swap(R64()&1,(void*)B0,(void*)B1,8)", why="its name", init=BNI, decl="a,b", mem=BN)
o("ossl/bn_div_words", "bn/bn_asm.c", "bn_div_words", "", "bn_div_words(R64()>>2,R64(),R64()|1ull<<62)", label="var", view="branch", why="bn_div.c: it should be made constant-time")
o("ossl/bn_mul_add_words", "bn/bn_asm.c", "bn_mul_add_words", "rp,ap,num", "bn_mul_add_words((void*)B0,(void*)B1,9,R64())", why="used by the constant-time Montgomery multiplication")
o("ossl/gf2m_mul_1x1", "bn/bn_gf2m.c", "bn_GF2m_mul_1x1", "r1,r0", "bn_GF2m_mul_1x1((void*)B0,(void*)B1,R64(),R64())", label="var", view="index", why="table indexed by bits of b")
o("ossl/mlkem_reduce", "ml_kem/ml_kem.c", "reduce", "", "reduce(R64()%(3329*3329))", why="comment: constant time via Barrett reduction")
o("ossl/mlkem_compress", "ml_kem/ml_kem.c", "compress", "bits", "compress(R64()%3329,10)", why="comment: Barrett reduction to achieve constant time")
o("ossl/mlkem_invntt", "ml_kem/ml_kem.c", "scalar_inverse_ntt", "s", "scalar_inverse_ntt((void*)B0)", why="constant time on all well-formed inputs (comment at the API)",
  init="for(int i=0;i<256;i++)H16(B0)[i]%=3329;")
o("ossl/x25519", "ec/curve25519.c", "x25519_scalar_mult", "out,scalar,point", "x25519_scalar_mult(B0,B1,B2)", pre="DEF:void OPENSSL_cleanse(void* p, size_t n) { memset(p, 0, n); }", why="Montgomery ladder with fe_cswap")

# ---- ML-KEM (pq-crystals), now and before the KyberSlash corrections
KS, DS = {"KeccakF1600_StatePermute", "rej_uniform"}, {"rej_eta"}      # static; the names of the others have a prefix
def k(name, srcs, fn, pub, call, root="kyber", **kw):
    group(root, " ".join("ref/%s.c" % s for s in srcs.split()), "-DKYBER_K=3")(
        name, fn if fn in KS else "pqcrystals_kyber768_ref_" + fn, pub, call, **kw)
SL = "KyberSlash: division of a secret by q; removed in 2023 and 2024"
CO = "for(int i=0;i<1024;i++)H16(B1)[i]%=3329;"
RD = "reduce ntt poly"
k("kyber/verify", "verify", "verify", "a,b,len", "verify(B0,B1,64)", why="comment: in constant time")
k("kyber/cmov", "verify", "cmov", "r,x,len", "cmov(B0,B1,32,R64()&1)", why="comment: runs in constant time")
k("kyber/cmov_int16", "verify", "cmov_int16", "r", "cmov_int16((void*)B0,R64(),R64()&1)", why="comment: runs in constant time")
k("kyber/montgomery_reduce", "reduce", "montgomery_reduce", "", "montgomery_reduce(R64())")
k("kyber/barrett_reduce", "reduce", "barrett_reduce", "", "barrett_reduce(R64())")
k("kyber/poly_tomsg", "verify " + RD, "poly_tomsg", "msg,a", "poly_tomsg(B0,(void*)B1)", init=CO)
k("kyber/poly_compress", "verify " + RD, "poly_compress", "r,a", "poly_compress(B0,(void*)B1)", init=CO)
k("kyber/polyvec_compress", "verify " + RD + " polyvec", "polyvec_compress", "r,a", "polyvec_compress(B0,(void*)B1)", init=CO)
k("kyber/poly_frommsg", "verify " + RD, "poly_frommsg", "r,msg", "poly_frommsg((void*)B0,B1)", why="history: a compiler made its mask a branch; it now uses cmov_int16")
k("kyber/ntt", "reduce ntt", "ntt", "r", "ntt((void*)B0)")
k("kyber/invntt", "reduce ntt", "invntt", "r", "invntt((void*)B0)")
k("kyber/cbd_eta2", "cbd", "poly_cbd_eta2", "r,buf", "poly_cbd_eta2((void*)B0,B1)")
k("kyber/keccakf", "fips202", "KeccakF1600_StatePermute", "state", "KeccakF1600_StatePermute((void*)B0)")
k("kyber/indcpa_dec", "verify fips202 cbd " + RD + " polyvec symmetric-shake randombytes indcpa", "indcpa_dec", "m,c,sk", "indcpa_dec(B0,B1,B2)")
k("kyber/rej_uniform", "verify fips202 cbd " + RD + " polyvec symmetric-shake randombytes indcpa", "rej_uniform", "r,len,buf,buflen", "rej_uniform((void*)B0,256,B1,504)",
  label="public", view="branch", why="rejection sampling of the public matrix")
k("kyber-old/poly_tomsg", RD, "poly_tomsg", "msg,a", "poly_tomsg(B0,(void*)B1)", root="kyber-old", label="var", view="div", why=SL, init=CO)
k("kyber-old/poly_compress", RD, "poly_compress", "r,a", "poly_compress(B0,(void*)B1)", root="kyber-old", label="var", view="div", why=SL, init=CO)
k("kyber-old/polyvec_compress", RD + " polyvec", "polyvec_compress", "r,a", "polyvec_compress(B0,(void*)B1)", root="kyber-old", label="var", view="div", why=SL, init=CO)

# ---- ML-DSA (pq-crystals)
def d(name, srcs, fn, pub, call, **kw):
    group("dilithium", " ".join("ref/%s.c" % s for s in srcs.split()), "-DDILITHIUM_MODE=3")(
        name, fn if fn in DS else "pqcrystals_dilithium3_ref_" + fn, pub, call, **kw)
PO = "fips202 symmetric-shake reduce rounding ntt poly"
d("dil/montgomery_reduce", "reduce", "montgomery_reduce", "", "montgomery_reduce(R64()>>10)")
d("dil/reduce32", "reduce", "reduce32", "", "reduce32(R64()>>34)")
d("dil/caddq", "reduce", "caddq", "", "caddq(R64())")
d("dil/power2round", "rounding", "power2round", "a0", "power2round((void*)B0,R64()%8380417)")
d("dil/decompose", "rounding", "decompose", "a0", "decompose((void*)B0,R64()%8380417)")
d("dil/ntt", "reduce ntt", "ntt", "a", "ntt((void*)B0)")
d("dil/invntt", "reduce ntt", "invntt_tomont", "a", "invntt_tomont((void*)B0)")
d("dil/make_hint", "rounding", "make_hint", "", "make_hint(R64()%600000-300000,R64()&1)", label="public", view="branch", why="branches; the hint is a part of the signature")
d("dil/use_hint", "rounding", "use_hint", "", "use_hint(R64()%8380417,R64()&1)", label="public", view="branch", why="branches; used in verification")
d("dil/poly_chknorm", PO, "poly_chknorm", "a,B", "poly_chknorm((void*)B0,500000)", label="public", view="branch",
  why="comment: it is ok to leak which coefficient violates the bound", init="for(int i=0;i<256;i++)((int*)B0)[i]%=501000;")
d("dil/rej_eta", PO, "rej_eta", "a,len,buf,buflen", "rej_eta((void*)B0,256,B1,227)", label="public", view="branch", why="rejection sampling: leaks which bytes are rejected")
d("dil/poly_challenge", PO, "poly_challenge", "c,seed", "poly_challenge((void*)B0,B1)", label="public", view="index", why="the challenge is derived from a part of the signature")

# ---- code that makes no claim
c = lambda name, src, *a, **k: group("crypto-algorithms", src)(name, *a, **dict(dict(label="var", why=README), **k))
c("ca/aes_encrypt", "aes.c", "aes_encrypt", "in,out,key,keysize", "aes_encrypt(B0,B1,(void*)B2,128)", view="index")
c("ca/des_crypt", "des.c", "des_crypt", "in,out,key", "des_crypt(B0,B1,(void*)B2)", view="index")
c("ca/blowfish_encrypt", "blowfish.c", "blowfish_encrypt", "in,out,keystruct", "blowfish_encrypt(B0,B1,(void*)B2)", view="index")
c("ca/arcfour", "arcfour.c", "arcfour_generate_stream", "state,out,len", "arcfour_generate_stream(B0,B1,24)", view="index")
c("ca/sha256", "sha256.c", "sha256_transform", "ctx,data", "sha256_transform((void*)B0,B1)", view="clean", label="ct",
  why="no claim made; additions, rotations and a loop of fixed length")
c("ca/md5", "md5.c", "md5_transform", "ctx,data", "md5_transform((void*)B0,B1)", view="clean", label="ct", why="no claim made; no branches and no tables")
c("ca/base64_encode", "base64.c", "base64_encode", "in,out,len,newline_flag", "base64_encode(B0,B1,30,0)", view="index")
group("tiny-aes", "aes.c")("tiny/aes_ecb", "AES_ECB_encrypt", "ctx,buf", "AES_ECB_encrypt((void*)B0,B1)", "var", "index", "table S-box")
group("tacle", "bench/sequential/rijndael_enc/rijndael_enc_libc.c bench/sequential/rijndael_enc/aes.c", "-Ibench/sequential/rijndael_enc")(
  "tacle/rijndael", "rijndael_enc_encrypt", "in_blk,out_blk,cx", "rijndael_enc_encrypt(B0,B1,(void*)B2)", "var", "index", "T-tables",
  init="((struct aes*)B2)->Nkey=4;((struct aes*)B2)->Nrnd=10;((struct aes*)B2)->mode=3;", decl="cx+0..15", mem="number of rounds in the key structure")
