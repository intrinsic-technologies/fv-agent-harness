import Harness.Proofs.ServiceDecodeDocFrame
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

def pos (s : X86.State σ) := frameAt s 88

def Moved (s : X86.State σ) := SpanAt (pos s) 8

def skip (j : Nat) (xs : Bytes) := j + xs.length - (ws xs).length

structure Scan (s t : X86.State σ) (j : Nat) (xs : Bytes) : Prop where
  fit : j + xs.length ≤ 4194304
  src : Resident t.external (rawAt j) xs
  here : gpr t 0 = rawAt j
  last : gpr t 9 = rawAt (j+xs.length)
  ptr : memLoad t.external (pos s) 64 = rawAt j

omit [Bindings] in
theorem ws_len (xs : Bytes) : (ws xs).length ≤ xs.length :=
  (List.dropWhile_sublist whitespace).length_le

omit [Bindings] in
theorem skip_len : skip j xs + (ws xs).length = j + xs.length := by
  have := ws_len xs
  unfold skip; omega

omit [Bindings] in
theorem skip_cons (space : whitespace b = true) :
    skip j (b::xs) = skip (j+1) xs ∧ ws (b::xs) = ws xs := by
  have eq : ws (b::xs) = ws xs := by simp [ws,List.dropWhile,space]
  exact ⟨by rw [skip,skip,List.length_cons,eq]; omega,eq⟩

omit [Bindings] in
theorem skip_stop (space : whitespace b ≠ true) :
    skip j (b::xs) = j ∧ ws (b::xs) = b::xs := by
  have eq : ws (b::xs) = b::xs := by simp [ws,List.dropWhile,space]
  exact ⟨by rw [skip,eq,Nat.add_sub_cancel],eq⟩

omit [Bindings] in
theorem rawAt_lt (lt : i < j) (le : j ≤ 4194304) : (rawAt i).toNat < (rawAt j).toNat := by
  rw [rawAt_nat (by omega),rawAt_nat le]; omega

omit [Bindings] in
theorem rawAt_ne (lt : i < j) (le : j ≤ 4194304) : rawAt i ≠ rawAt j := by
  intro eq
  have h := rawAt_lt lt le
  rw [eq] at h; exact Nat.lt_irrefl _ h

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Scan.move (r : Scan s t j xs) (mem : u.external = t.external)
    (head : gpr u 0 = gpr t 0) (last : gpr u 9 = gpr t 9) : Scan s u j xs :=
  ⟨r.fit,mem.symm ▸ r.src,head.trans r.here,last.trans r.last,mem.symm ▸ r.ptr⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Scan.less (r : Scan s t j (b::xs)) : (gpr t 0).toNat < (gpr t 9).toNat := by
  rw [r.here,r.last]
  exact rawAt_lt (by rw [List.length_cons]; omega) r.fit

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Scan.neq (r : Scan s t j (b::xs)) : gpr t 0 ≠ gpr t 9 := by
  intro h
  have := r.less
  rw [h] at this; exact Nat.lt_irrefl _ this

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Scan.eq (r : Scan s t j []) : gpr t 0 = gpr t 9 := by rw [r.here,r.last]; rfl

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Scan.byte (r : Scan s t j (b::xs)) :
    memLoad t.external (gpr t 0 + 0) 8 = b.toBitVec := by
  have rd := resident8 r.src 0 (by simp)
  rw [r.here,show rawAt j + 0 = bump (rawAt j) 0 from rfl]
  exact rd

theorem Scan.rd [Separate σ] (r : Scan s t j (b::xs)) (p : InReply s t pc 0) :
    DataReadable t (gpr t 0 + 0) 1 := by
  have := r.fit
  rw [List.length_cons] at this
  have := rawAt_nat (i := j) (by omega)
  rw [r.here,show rawAt j + 0 = rawAt j from BitVec.add_zero _]
  exact p.loaded.read (.inl (by omega))

theorem Scan.next (r : Scan s t j (b::xs)) (args : ReplyArgs s)
    (d : Changed t.external u.external (Moved s)) (head : gpr u 0 = gpr t 0 + 1)
    (last : gpr u 9 = gpr t 9) (ptr : memLoad u.external (pos s) 64 = gpr u 0) :
    Scan s u (j+1) xs := by
  rw [head,r.here,← rawAt_next] at ptr
  rw [r.last,List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega] at last
  have := r.fit
  rw [List.length_cons] at this
  have := rawAt_nat (i := j+1) (by omega)
  have := args.depth
  have := args.localNat 88 (by decide)
  have tail : Resident t.external (rawAt (j+1)) xs := by
    rw [rawAt_next]; exact (show Resident t.external (rawAt j) ([b] ++ xs) from r.src).tail
  exact ⟨by omega,d.bytes tail (by omega) (by unfold Moved pos SpanAt; intros; omega),
    by rw [head,r.here,rawAt_next],last,ptr⟩

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
