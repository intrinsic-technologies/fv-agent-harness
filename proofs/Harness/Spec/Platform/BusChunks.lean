import Harness.Spec.KernelRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
namespace JobChannel.HTTPS.Agent.Low
open Kernel.Spec.PinnedKernel Kernel.Spec.Elf Kernel.Spec.Statement

private def parts : List (Array UInt8) := [
  elfChunk0, elfChunk1, elfChunk2, elfChunk3, elfChunk4, elfChunk5, elfChunk6, elfChunk7,
  elfChunk8, elfChunk9, elfChunk10, elfChunk11, elfChunk12, elfChunk13, elfChunk14, elfChunk15,
  elfChunk16, elfChunk17, elfChunk18, elfChunk19, elfChunk20, elfChunk21, elfChunk22, elfChunk23,
  elfChunk24, elfChunk25, elfChunk26, elfChunk27, elfChunk28, elfChunk29, elfChunk30, elfChunk31,
  elfChunk32, elfChunk33, elfChunk34, elfChunk35, elfChunk36, elfChunk37, elfChunk38, elfChunk39,
  elfChunk40, elfChunk41, elfChunk42, elfChunk43, elfChunk44, elfChunk45, elfChunk46, elfChunk47,
  elfChunk48, elfChunk49, elfChunk50, elfChunk51, elfChunk52, elfChunk53, elfChunk54, elfChunk55,
  elfChunk56, elfChunk57, elfChunk58, elfChunk59, elfChunk60, elfChunk61, elfChunk62, elfChunk63,
  elfChunk64, elfChunk65, elfChunk66, elfChunk67, elfChunk68, elfChunk69, elfChunk70, elfChunk71,
  elfChunk72, elfChunk73, elfChunk74, elfChunk75, elfChunk76, elfChunk77, elfChunk78, elfChunk79,
  elfChunk80, elfChunk81, elfChunk82, elfChunk83, elfChunk84, elfChunk85, elfChunk86, elfChunk87,
  elfChunk88, elfChunk89, elfChunk90, elfChunk91, elfChunk92, elfChunk93, elfChunk94, elfChunk95,
  elfChunk96, elfChunk97, elfChunk98, elfChunk99, elfChunk100, elfChunk101, elfChunk102, elfChunk103,
  elfChunk104, elfChunk105, elfChunk106, elfChunk107, elfChunk108, elfChunk109, elfChunk110, elfChunk111,
  elfChunk112, elfChunk113, elfChunk114, elfChunk115, elfChunk116, elfChunk117, elfChunk118, elfChunk119,
  elfChunk120, elfChunk121, elfChunk122, elfChunk123, elfChunk124, elfChunk125, elfChunk126, elfChunk127,
  elfChunk128, elfChunk129, elfChunk130, elfChunk131, elfChunk132, elfChunk133, elfChunk134, elfChunk135
]

private theorem pinned : pinnedKernel.kernelBytes = concatChunks parts := rfl

private theorem foldl_append_toList (l : List (Array UInt8)) (acc : Array UInt8) :
    (l.foldl Array.append acc).toList = acc.toList ++ (l.map Array.toList).flatten := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
    rw [ih]
    show (acc ++ c).toList ++ _ = _
    rw [Array.toList_append, List.append_assoc]

private def lookup : List (Array UInt8) → Nat → UInt8
  | [], _ => 0
  | c :: cs, n => if h : n < c.size then c[n] else lookup cs (n - c.size)

private theorem lookup_eq (cs : List (Array UInt8)) (n : Nat) :
    ((cs.map Array.toList).flatten[n]?).getD 0 = lookup cs n := by
  induction cs generalizing n with
  | nil => simp [lookup]
  | cons c cs ih =>
    rw [lookup,List.map_cons,List.flatten_cons]
    split
    · rename_i h
      have lt : n < c.toList.length := by simpa only [Array.length_toList]
      rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt,Option.getD_some]
      rfl
    · rename_i h
      rw [List.getElem?_append_right (by rw [Array.length_toList]; omega),
        Array.length_toList,ih]

private theorem lookup_chunk {k : Nat} {l : List (Array UInt8)}
    (sizes : ∀ c ∈ l.take (k+1), c.size = 512)
    (hk : k < l.length) (j : Nat) (hj : j < 512) :
    lookup l (512 * k + j) = lookup [l[k]] j := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => contradiction
    | cons c cs =>
      have size := sizes c (by simp)
      have ok : j < c.size := by omega
      simp only [Nat.mul_zero,Nat.zero_add,List.getElem_cons_zero,lookup,dite_eq_left ok]
  | succ k ih =>
    cases l with
    | nil => contradiction
    | cons c cs =>
      have size := sizes c (by simp)
      have ge : ¬512 * (k+1) + j < c.size := by omega
      rw [lookup,dite_eq_right ge,show 512*(k+1)+j-c.size = 512*k+j by omega,List.getElem_cons_succ]
      exact ih (fun b mem => sizes _ (by rw [List.take_succ_cons]; exact List.mem_cons_of_mem c mem)) _

private theorem uniform : ∀ c ∈ parts.take 64, c.size = 512 := by
  have checked : (parts.take 64).all (fun c => c.size == 512) = true := by decide +kernel
  exact fun c mem => beq_iff_eq.mp (List.all_eq_true.mp checked c mem)

private theorem indexBound (i : Nat) (h : i < 0x8000) : i / 512 < parts.length := by
  rw [show parts.length = 136 from rfl]
  omega

def octet (i : Nat) :=
  if h : i < 0x8000 then lookup [parts[i/512]'(indexBound i h)] (i%512) else lookup parts i

theorem octet_eq (i : Nat) : baByte pinnedKernel.kernelBytes i = octet i := by
  have any (x : ByteArray) : baByte x i = (x.data.toList[i]?).getD 0 := by
    unfold baByte
    have eq : x.data.toList.length = x.size := Array.length_toList ..
    split
    · rw [List.getElem?_eq_getElem (by omega),Option.getD_some]
      rfl
    · rw [List.getElem?_eq_none (by omega)]
      rfl
  rw [any,pinned]
  simp only [concatChunks,foldl_append_toList,List.nil_append,lookup_eq,octet]
  split
  · rename_i h
    have pre : parts.take (i/512+1) <+: parts.take 64 :=
      by
        have pre := List.take_prefix (i/512 + 1) (parts.take 64)
        rwa [List.take_take,Nat.min_eq_left (by omega)] at pre
    have align := lookup_chunk (k := i/512) (l := parts)
      (fun c mem => uniform c (pre.subset mem)) (indexBound _ h) (i%512) (by omega)
    rwa [Nat.div_add_mod] at align
  · rfl

abbrev Word := BitVec 64
variable {p : Word} {bs : List UInt8}

def bytes (p : Word) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => octet (0x1000 + (p.toNat-0x200000+i)))

structure Slice (p : Word) (bs : List UInt8) : Prop where
  lo : 0x200000 ≤ p.toNat
  hi : p.toNat + bs.length ≤ 0x20bd97
  link : bytes p bs.length = bs

theorem Slice.atByte (h : Slice p bs) (j : Nat) (hj : j < bs.length) :
    bs[j] = baByte pinnedKernel.kernelBytes (0x1000 + (p.toNat-0x200000+j)) := by
  rw [octet_eq]
  have found := congrArg (fun xs => xs[j]?) h.link
  simp only [bytes,List.getElem?_map,List.getElem?_range hj,Option.map_some,
    List.getElem?_eq_getElem hj] at found
  exact Option.some.inj found.symm

end JobChannel.HTTPS.Agent.Low
