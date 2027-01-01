(* ======================================================== *)
(*  TextIOProg: ported from HOL4's
    basis/TextIOProgScript.sml
    A definition theory, with 10 definitions, 2 datatypes and no
    theorems.  Needed by SexpProg.ml, TextIOProof.ml, basis_ffi.ml,
    candle_kernelProg.ml and ml_hol_kernel_funsProg.ml.  *)
(* ======================================================== *)

(*
  Module for text-based I/O with the underlying file system.
*)

needs "basis/CharProg.ml";;
needs "basis/CommandLineProg.ml";;
needs "basis/DoubleProg.ml";;
needs "basis/IntProg.ml";;
needs "basis/MapProg.ml";;
needs "basis/Marshalling.ml";;
needs "basis/MarshallingProg.ml";;
needs "basis/PrettyPrinterProg.ml";;
needs "basis/SetProg.ml";;
needs "basis/pure/mlstring.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "TextIOProg"
  ["CommandLineProg"; "MarshallingProg"; "ml_prog"; "ml_translator"];;

(* HOL4 TextIOProgScript.sml:11: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:13: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:15: ML code, not ported *)

let instream_INDUCT,instream_RECURSION = define_datatype
  "instream =
     Instream mlstring";;

let outstream_INDUCT,outstream_RECURSION = define_datatype
  "outstream =
     Outstream mlstring";;

let get_out_def = new_definition
  `get_out (Outstream s) = s`;;

let get_in_def = new_definition
  `get_in (Instream s) = s`;;

(* HOL4 TextIOProgScript.sml:33-36: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:38-45: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:47-49: the ML values that the definitions below
   antiquote *)

cake_declare "instreambuffered_type_num" `:num`;;

let instreambuffered_con_stamp_def = new_definition
  `instreambuffered_con_stamp = OPTION_MAP SND (SOME (4,TypeStamp (implode
  "InstreamBuffered") instreambuffered_type_num))`;;
add_simp instreambuffered_con_stamp_def;;

(* HOL4 TextIOProgScript.sml:55-58: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:60: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:62-67: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:69-74: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:76: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:78-81: the ML values that the definitions below
   antiquote *)

let BadFileName_exn_def = new_definition
  `BadFileName_exn v = (v = semanticPrimitives_Conv (SOME (ExnStamp 5)) [])`;;

let InvalidFD_exn_def = new_definition
  `InvalidFD_exn v = (v = semanticPrimitives_Conv (SOME (ExnStamp 6)) [])`;;

let EndOfFile_exn_def = new_definition
  `EndOfFile_exn v = (v = semanticPrimitives_Conv (SOME (ExnStamp 7)) [])`;;

let IllegalArgument_exn_def = new_definition
  `IllegalArgument_exn v = (v = semanticPrimitives_Conv (SOME (ExnStamp 8))
  [])`;;

(* HOL4 TextIOProgScript.sml:99-113: the ML values that the definitions
   below antiquote *)

(* HOL4 TextIOProgScript.sml:115: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:117: ML code, not ported *)

(* stdout, stderr *)

let stdOut_def = new_definition
  `stdOut = Outstream (implode (MAP (CHR o w2n) (n2w8 1)))`;;

let stdErr_def = new_definition
  `stdErr = Outstream (implode (MAP (CHR o w2n) (n2w8 2)))`;;

(* HOL4 TextIOProgScript.sml:129: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:131-133: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:135-137: ML code, not ported *)


(* HOL4 TextIOProgScript.sml:140: ML code, not ported *)

(* Note how we are in a local block: declarations are not exported. This is
   because we want to only expose the more efficient, buffered input to users. *)

let raw_stdIn_def = new_definition
  `raw_stdIn = Instream (implode (MAP (CHR o w2n) (n2w8 0)))`;;

(* HOL4 TextIOProgScript.sml:149: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:151-153: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:155-163: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:165-171: ML code, not ported *)

(* writei: higher-lever write function which calls #write until something is written or
* a filesystem error is raised and outputs the number of bytes written.
* It assumes that iobuff is initialised
* write: idem, but keeps writing until the whole (specified part of the) buffer
* is written *)
(* HOL4 TextIOProgScript.sml:178-195: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:197-205: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:207: ML code, not ported *)

(* Output functions on given file descriptor *)
(* HOL4 TextIOProgScript.sml:210-213: ML code, not ported *)

(* writes a string into a file *)
(* HOL4 TextIOProgScript.sml:216-220: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:222-225: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:227-235: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:237-243: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:245: ML code, not ported *)

(* wrapper for ffi call *)
(* HOL4 TextIOProgScript.sml:248-256: ML code, not ported *)

(* val raw_input : in_channel -> bytes -> int -> int -> int
* input ic buf pos len reads up to len characters from the given channel ic,
* storing them in byte sequence buf, starting at character number pos. *)
(* TODO: input0 as local fun *)
(* HOL4 TextIOProgScript.sml:262-271: ML code, not ported *)

(* helper function:
   extend a byte array, or, more accurately
   copy a byte array into a new one twice the size *)
(* HOL4 TextIOProgScript.sml:276-282: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:284: ML code, not ported *)

(*Buffered IO section*)

(*Open a buffered stdin with a buffer size of bsize.
  Force 1028 <= size < 256^2*)
(* HOL4 TextIOProgScript.sml:290-295: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:297-299: ML code, not ported *)

(*Open a buffered instream with a buffer size of bsize.
  Force 1028 <= size < 256^2*)
(* HOL4 TextIOProgScript.sml:303-312: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:314-316: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:318-322: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:324: ML code, not ported *)
(*input helper function for the case when there are
  enough bytes in instream buffer*)
(* HOL4 TextIOProgScript.sml:327-337: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:339: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:341-352: ML code, not ported *)
           (*If there arent enough bytes in the buffer: copy all of the bytes
           in the buffer and then refill it, and copy the remaining bytes *)
(* HOL4 TextIOProgScript.sml:355-359: ML code, not ported *)
           (*If there are enough bytes in the buffer, just copy them*)
(* HOL4 TextIOProgScript.sml:361-364: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:366: ML code, not ported *)

(* wrapper for ffi call *)
(* HOL4 TextIOProgScript.sml:369-377: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:379-385: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:387-395: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:397-406: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:408: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:410-416: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:418-424: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:426: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:428-435: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:437-452: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:454-459: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:461-473: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:475: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:477-479: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:481-483: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:485-491: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:493: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:495-500: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:502-507: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:509-514: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:516-527: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:529-542: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:544-554: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:556-566: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:568: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:570-573: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:575-583: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:585-592: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:594-596: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:598-606: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:608-611: ML code, not ported *)

(* TODO Maybe should be removed in favor of inputAllTokensFrom? *)
(* HOL4 TextIOProgScript.sml:614-622: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:624-632: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:634-644: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:646-656: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:658-668: ML code, not ported *)

(* HOL4 TextIOProgScript.sml:670-671: ML code, not ported *)

(* stdout_refs, which another file uses, is made by ML code of the source;
   this is its definition *)
let stdout_refs_def = new_definition
  `stdout_refs = []`;;

(* stderr_refs, which another file uses, is made by ML code of the source;
   this is its definition *)
let stderr_refs_def = new_definition
  `stderr_refs = []`;;

(* raw_stdin_refs, which another file uses, is made by ML code of the
   source; this is its definition *)
let raw_stdin_refs_def = new_definition
  `raw_stdin_refs = []`;;

(* TextIOProg_st_9, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIOProg_st_9_def = new_specification ["TextIOProg_st_9"] (prove
 (`?(TextIOProg_st_9':'a ffi_state->'a semanticPrimitives_state). T`,
  CHEAT_TAC));;

(* iobuff_loc, which another file uses, is made by ML code of the source;
   this is its definition *)
let iobuff_loc_def = new_definition
  `iobuff_loc = semanticPrimitives_Loc T (LENGTH exp_for_dec_enc_refs +
  LENGTH padlen_dec_refs + LENGTH maxsmall_dec_refs + LENGTH pp_fun_refs +
  LENGTH some_chars_vector_refs + LENGTH MapProg_ratio_refs + LENGTH
  MapProg_delta_refs + LENGTH empty_refs + LENGTH SetProg_ratio_refs + LENGTH
  SetProg_delta_refs + LENGTH empty_1_refs + 1 + LENGTH flt_max_refs + LENGTH
  maxulp_refs + LENGTH twicemaxulp_refs + LENGTH posinf64_refs + LENGTH
  neginf64_refs + LENGTH posmin64_refs + LENGTH poszero64_refs)`;;

(* INSTREAM_TYPE, which another file uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let INSTREAM_TYPE_def = new_specification ["INSTREAM_TYPE"] (prove
 (`?(INSTREAM_TYPE':instream->semanticPrimitives_v->bool).
  !(x_1_x1_1_:mlstring) (v:semanticPrimitives_v). INSTREAM_TYPE' (Instream
  x_1_x1_1_) v <=> (?(v1_1:semanticPrimitives_v). v = semanticPrimitives_Conv
  (SOME (TypeStamp (implode "Instream") 13)) [v1_1] /\ STRING_TYPE x_1_x1_1_
  v1_1)`,
  CHEAT_TAC));;

(* OUTSTREAM_TYPE, which another file uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let OUTSTREAM_TYPE_def = new_specification ["OUTSTREAM_TYPE"] (prove
 (`?(OUTSTREAM_TYPE':outstream->semanticPrimitives_v->bool).
  !(x_1_x1_1_:mlstring) (v:semanticPrimitives_v). OUTSTREAM_TYPE' (Outstream
  x_1_x1_1_) v <=> (?(v1_1:semanticPrimitives_v). v = semanticPrimitives_Conv
  (SOME (TypeStamp (implode "Outstream") 14)) [v1_1] /\ STRING_TYPE x_1_x1_1_
  v1_1)`,
  CHEAT_TAC));;

(* raw_stdin_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let raw_stdin_v_def = new_specification ["raw_stdin_v"] (prove
 (`?(raw_stdin_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* stdout_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let stdout_v_def = new_specification ["stdout_v"] (prove
 (`?(stdout_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* stderr_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let stderr_v_def = new_specification ["stderr_v"] (prove
 (`?(stderr_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_raw_openIn_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_raw_openIn_v_def = new_specification ["TextIO_raw_openIn_v"] (prove
 (`?(TextIO_raw_openIn_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_raw_closeIn_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_raw_closeIn_v_def = new_specification
  ["TextIO_raw_closeIn_v"] (prove
 (`?(TextIO_raw_closeIn_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_closeOut_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_closeOut_v_def = new_specification ["TextIO_closeOut_v"] (prove
 (`?(TextIO_closeOut_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_writei_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_writei_v_def = new_specification ["TextIO_writei_v"] (prove
 (`?(TextIO_writei_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_write_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_write_v_def = new_specification ["TextIO_write_v"] (prove
 (`?(TextIO_write_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_output1_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_output1_v_def = new_specification ["TextIO_output1_v"] (prove
 (`?(TextIO_output1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_output_aux_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_output_aux_v_def = new_specification ["TextIO_output_aux_v"] (prove
 (`?(TextIO_output_aux_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_output_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_output_v_def = new_specification ["TextIO_output_v"] (prove
 (`?(TextIO_output_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_print_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_print_v_def = new_specification ["TextIO_print_v"] (prove
 (`?(TextIO_print_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_print_err_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_print_err_v_def = new_specification ["TextIO_print_err_v"] (prove
 (`?(TextIO_print_err_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_read_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let TextIO_read_v_def = new_specification ["TextIO_read_v"] (prove
 (`?(TextIO_read_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_read_into_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_read_into_v_def = new_specification ["TextIO_read_into_v"] (prove
 (`?(TextIO_read_into_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_raw_input_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_raw_input_v_def = new_specification ["TextIO_raw_input_v"] (prove
 (`?(TextIO_raw_input_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_openStdInSetBufferSize_v, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
let TextIO_openStdInSetBufferSize_v_def = new_specification
  ["TextIO_openStdInSetBufferSize_v"] (prove
 (`?(TextIO_openStdInSetBufferSize_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_openStdIn_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_openStdIn_v_def = new_specification ["TextIO_openStdIn_v"] (prove
 (`?(TextIO_openStdIn_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_openInSetBufferSize_v, which another file uses, is made by ML code
   of the source; its value is a program that the port leaves out *)
let TextIO_openInSetBufferSize_v_def = new_specification
  ["TextIO_openInSetBufferSize_v"] (prove
 (`?(TextIO_openInSetBufferSize_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_openIn_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_openIn_v_def = new_specification ["TextIO_openIn_v"] (prove
 (`?(TextIO_openIn_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_closeIn_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_closeIn_v_def = new_specification ["TextIO_closeIn_v"] (prove
 (`?(TextIO_closeIn_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_refillBuffer_with_read_v, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
let TextIO_refillBuffer_with_read_v_def = new_specification
  ["TextIO_refillBuffer_with_read_v"] (prove
 (`?(TextIO_refillBuffer_with_read_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_input1_aux_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_input1_aux_v_def = new_specification ["TextIO_input1_aux_v"] (prove
 (`?(TextIO_input1_aux_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_peekChar_aux_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_peekChar_aux_v_def = new_specification
  ["TextIO_peekChar_aux_v"] (prove
 (`?(TextIO_peekChar_aux_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_input1_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_input1_v_def = new_specification ["TextIO_input1_v"] (prove
 (`?(TextIO_input1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_peekChar_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_peekChar_v_def = new_specification ["TextIO_peekChar_v"] (prove
 (`?(TextIO_peekChar_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_input_aux_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_input_aux_v_def = new_specification ["TextIO_input_aux_v"] (prove
 (`?(TextIO_input_aux_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_input_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_input_v_def = new_specification ["TextIO_input_v"] (prove
 (`?(TextIO_input_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_print_list_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_print_list_v_def = new_specification ["TextIO_print_list_v"] (prove
 (`?(TextIO_print_list_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_find_surplus_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_find_surplus_v_def = new_specification
  ["TextIO_find_surplus_v"] (prove
 (`?(TextIO_find_surplus_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputUntil_1_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_inputUntil_1_v_def = new_specification
  ["TextIO_inputUntil_1_v"] (prove
 (`?(TextIO_inputUntil_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_refillBuffer_with_read_guard_v, which another file uses, is made
   by ML code of the source; its value is a program that the port leaves out *)
let TextIO_refillBuffer_with_read_guard_v_def = new_specification
  ["TextIO_refillBuffer_with_read_guard_v"] (prove
 (`?(TextIO_refillBuffer_with_read_guard_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputUntil_2_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_inputUntil_2_v_def = new_specification
  ["TextIO_inputUntil_2_v"] (prove
 (`?(TextIO_inputUntil_2_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputLineWith_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let TextIO_inputLineWith_v_def = new_specification
  ["TextIO_inputLineWith_v"] (prove
 (`?(TextIO_inputLineWith_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputLineTokens_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let TextIO_inputLineTokens_v_def = new_specification
  ["TextIO_inputLineTokens_v"] (prove
 (`?(TextIO_inputLineTokens_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputAllTokens_aux_v, which another file uses, is made by ML code
   of the source; its value is a program that the port leaves out *)
let TextIO_inputAllTokens_aux_v_def = new_specification
  ["TextIO_inputAllTokens_aux_v"] (prove
 (`?(TextIO_inputAllTokens_aux_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputAllTokens_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let TextIO_inputAllTokens_v_def = new_specification
  ["TextIO_inputAllTokens_v"] (prove
 (`?(TextIO_inputAllTokens_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputAllTokensFile_v, which another file uses, is made by ML code
   of the source; its value is a program that the port leaves out *)
let TextIO_inputAllTokensFile_v_def = new_specification
  ["TextIO_inputAllTokensFile_v"] (prove
 (`?(TextIO_inputAllTokensFile_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_open_option_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_open_option_v_def = new_specification
  ["TextIO_open_option_v"] (prove
 (`?(TextIO_open_option_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_consume_rest_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_consume_rest_v_def = new_specification
  ["TextIO_consume_rest_v"] (prove
 (`?(TextIO_consume_rest_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputAllTokensFrom_v, which another file uses, is made by ML code
   of the source; its value is a program that the port leaves out *)
let TextIO_inputAllTokensFrom_v_def = new_specification
  ["TextIO_inputAllTokensFrom_v"] (prove
 (`?(TextIO_inputAllTokensFrom_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputLine_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_inputLine_v_def = new_specification ["TextIO_inputLine_v"] (prove
 (`?(TextIO_inputLine_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputLines_aux_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let TextIO_inputLines_aux_v_def = new_specification
  ["TextIO_inputLines_aux_v"] (prove
 (`?(TextIO_inputLines_aux_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputLines_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_inputLines_v_def = new_specification ["TextIO_inputLines_v"] (prove
 (`?(TextIO_inputLines_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputLinesFile_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let TextIO_inputLinesFile_v_def = new_specification
  ["TextIO_inputLinesFile_v"] (prove
 (`?(TextIO_inputLinesFile_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputLinesStdIn_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let TextIO_inputLinesStdIn_v_def = new_specification
  ["TextIO_inputLinesStdIn_v"] (prove
 (`?(TextIO_inputLinesStdIn_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_extend_array_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_extend_array_v_def = new_specification
  ["TextIO_extend_array_v"] (prove
 (`?(TextIO_extend_array_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputBuff_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_inputBuff_v_def = new_specification ["TextIO_inputBuff_v"] (prove
 (`?(TextIO_inputBuff_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputAll_aux_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_inputAll_aux_v_def = new_specification
  ["TextIO_inputAll_aux_v"] (prove
 (`?(TextIO_inputAll_aux_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputAll_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_inputAll_v_def = new_specification ["TextIO_inputAll_v"] (prove
 (`?(TextIO_inputAll_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_inputAllFrom_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_inputAllFrom_v_def = new_specification
  ["TextIO_inputAllFrom_v"] (prove
 (`?(TextIO_inputAllFrom_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_fold_chars_loop_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let TextIO_fold_chars_loop_v_def = new_specification
  ["TextIO_fold_chars_loop_v"] (prove
 (`?(TextIO_fold_chars_loop_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_fold_lines_loop_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let TextIO_fold_lines_loop_v_def = new_specification
  ["TextIO_fold_lines_loop_v"] (prove
 (`?(TextIO_fold_lines_loop_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_foldChars_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_foldChars_v_def = new_specification ["TextIO_foldChars_v"] (prove
 (`?(TextIO_foldChars_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* TextIO_foldLines_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let TextIO_foldLines_v_def = new_specification ["TextIO_foldLines_v"] (prove
 (`?(TextIO_foldLines_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* and the interface *)
let _ = unhide_overloads ();;
