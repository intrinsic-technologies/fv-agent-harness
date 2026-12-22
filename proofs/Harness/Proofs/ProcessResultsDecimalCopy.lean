import Harness.Proofs.ProcessResultsDecimalRegions

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)

structure Copy where
  code : Region
  head : Nat
  done : Nat
  next : Nat
  src : Reg
  dst : Reg
  index : Reg
  count : Reg
  tmp : Reg

def unsignedCopy : Copy := ⟨unsignedCode,0x1310,0x1320,0x1324,1,0,2,8,6⟩
def signedCopy : Copy := ⟨signedCode,0x13d0,0x13e0,0x13e4,8,0,1,9,2⟩
def minusCopy : Copy := ⟨minusCode,0x14d0,0x14e1,0x14e5,9,8,0,10,1⟩

def Copy.free (b : Copy) (r : Reg) : Prop := r ≠ b.index ∧ r ≠ b.tmp

def CopyStep (b : Copy) : Prop :=
  ∀ {s : CPU}, Binary.Site b.code s b.head → Loaded s.external →
    Area (gpr s b.src + gpr s b.index) 1 → Area (gpr s b.dst + gpr s b.index) 1 →
    0x10000c000 ≤ (gpr s b.dst + gpr s b.index).toNat →
    ∃ t, ToolsTrace.LocalPath b.code s t ∧ Binary.Site b.code t
        (if gpr s b.count = gpr s b.index + 1 then b.done else b.head) ∧
      t.external = memStore s.external (gpr s b.dst + gpr s b.index)
        (memLoad s.external (gpr s b.src + gpr s b.index) 8) ∧
      gpr t b.index = gpr s b.index + 1 ∧ ∀ j, j ≠ b.index → j ≠ b.tmp → gpr t j = gpr s j

def Increment (b : Copy) : Prop :=
  ∀ {s : CPU}, Binary.Site b.code s b.done → Loaded s.external →
    gpr s 7 = 0x10000c000 → ∃ t, ToolsTrace.PutBlock s t b.next 0x10000c008
      (memLoad s.external 0x10000c008 64 + gpr s b.count)

structure Certified (b : Copy) : Prop where
  found : b.code.found ToolsElf.image
  range : (pcAt b.code.base).toNat ≤ (pcAt b.done).toNat ∧
    (pcAt b.done).toNat < (pcAt b.code.base).toNat + b.code.bytes.length
  step : CopyStep b
  increment : Increment b
  src : b.free b.src
  dst : b.free b.dst
  count : b.free b.count
  arg : b.free 7

variable {b : Copy} {s t : CPU} {src dst : Word} {bs : Bytes}

structure Inputs (b : Copy) (s : CPU) (src dst : Word) (bs : Bytes) : Prop where
  mem : Loaded s.external
  data : Resident s.external src bs
  srcArea : Area src bs.length
  dstArea : Area dst bs.length
  low : 0x10000c000 ≤ dst.toNat
  separate : dst.toNat + bs.length ≤ src.toNat ∨ src.toNat + bs.length ≤ dst.toNat
  read : gpr s b.src = src
  write : gpr s b.dst = dst
  len : gpr s b.count = BitVec.ofNat 64 bs.length

structure Copied (b : Copy) (s t : CPU) (dst : Word) (bs : Bytes) : Prop where
  path : ToolsTrace.LocalPath b.code s t
  finish : Binary.Site b.code t b.done
  buffer : Resident t.external dst bs
  change : Changed s.external t.external (SpanAt dst bs.length)
  keep : ∀ j, j ≠ b.index → j ≠ b.tmp → gpr t j = gpr s j

private theorem advanceCopy (cert : Certified b) {i : Nat} (h : Inputs b s src dst bs)
    (pos : Binary.Site b.code s b.head) (index : gpr s b.index = BitVec.ofNat 64 i)
    (lt : i < bs.length) (done : Resident s.external dst (bs.take i)) :
    ∃ t, ToolsTrace.LocalPath b.code s t ∧ Binary.Site b.code t (if i+1 = bs.length then b.done else b.head) ∧
      Inputs b t src dst bs ∧ gpr t b.index = BitVec.ofNat 64 (i+1) ∧
      Resident t.external dst (bs.take (i+1)) ∧ Changed s.external t.external (SpanAt dst bs.length) ∧
      ∀ j, j ≠ b.index → j ≠ b.tmp → gpr t j = gpr s j := by
  have areas := h.srcArea
  have aread := h.dstArea
  unfold Area at areas aread
  have low := h.low
  have sep := h.separate
  have fromSrc := bump_nat src i (by omega)
  have toDst := bump_nat dst i (by omega)
  have input : gpr s b.src + gpr s b.index = bump src i := by rw [h.read,index]; rfl
  have output : gpr s b.dst + gpr s b.index = bump dst i := by rw [h.write,index]; rfl
  obtain ⟨t,walk,next,mem,count,keep⟩ := cert.step pos h.mem
    (by rw [input]; unfold Area; omega) (by rw [output]; unfold Area; omega)
    (by rw [output]; omega)
  rw [input,output,byte_load (h.data i lt)] at mem
  have step : gpr s b.index + 1 = BitVec.ofNat 64 (i+1) := by rw [index,BitVec.ofNat_add]; rfl
  have last : gpr s b.count = gpr s b.index + 1 ↔ i+1 = bs.length := by
    rw [h.len,step]
    constructor
    · intro eq
      have nat := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at nat
      omega
    · intro eq; rw [eq]
  simp only [last] at next
  have ch : Changed s.external t.external (SpanAt (bump dst i) 1) := by
    rw [mem]
    exact change _ _ _ ⟨by omega,by omega⟩
  have bytes := ch.bytes h.data (by omega) (by unfold SpanAt; intros; omega)
  have len : (bs.take i).length = i := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have snoc := h.mem.snoc (b := bs[i]) done (by unfold Area; omega) low
  rw [len] at snoc
  refine ⟨t,walk,next,⟨ch.live h.mem,bytes,h.srcArea,h.dstArea,low,sep,?_,?_,?_⟩,count.trans step,
    ?_,ch.widen (by unfold SpanAt; intros; omega),keep⟩
  · exact (keep _ cert.src.1 cert.src.2).trans h.read
  · exact (keep _ cert.dst.1 cert.dst.2).trans h.write
  · exact (keep _ cert.count.1 cert.count.2).trans h.len
  · rw [mem,List.take_succ_eq_append_getElem lt]; exact snoc

private theorem loop (cert : Certified b) (n : Nat) {i : Nat} (left : bs.length = i+n+1)
    (h : Inputs b s src dst bs) (pos : Binary.Site b.code s b.head)
    (index : gpr s b.index = BitVec.ofNat 64 i) (done : Resident s.external dst (bs.take i)) :
    ∃ t, Copied b s t dst bs := by
  induction n generalizing s i with
  | zero =>
    obtain ⟨t,walk,out,_,_,data,ch,keep⟩ := advanceCopy cert h pos index (by omega) done
    rw [ite_eq_left (by omega)] at out
    rw [List.take_of_length_le (by omega)] at data
    exact ⟨t,walk,out,data,ch,keep⟩
  | succ n ih =>
    obtain ⟨t,walk,out,next,count,data,ch,keep⟩ := advanceCopy cert h pos index (by omega) done
    rw [ite_eq_right (by omega)] at out
    obtain ⟨u,after⟩ := ih (i := i+1) (by omega) next out count data
    exact ⟨u,walk.join after.path,after.finish,after.buffer,ch.trans after.change,
      fun j p q => (after.keep j p q).trans (keep j p q)⟩

theorem Inputs.copy (cert : Certified b) (h : Inputs b s src dst bs) (pos : Binary.Site b.code s b.head)
    (start : gpr s b.index = 0) (positive : 0 < bs.length) :
    ∃ t, Copied b s t dst bs :=
  loop cert (bs.length-1) (i := 0) (by omega) h pos start Resident.nil

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
