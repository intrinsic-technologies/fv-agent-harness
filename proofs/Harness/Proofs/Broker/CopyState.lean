import Harness.Proofs.Broker.CopyAddress

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {l : Part} {q : Nat}

structure ByteSource (s : X86.State σ) (x : Word) (raw : Bytes) : Prop where
  read : ∀ i, i < raw.length → DataReadable s (bump x i) 1
  data : Resident s.external x raw

theorem ByteSource.move (r : ByteSource s x raw) (ch : Change s t lo hi)
    (fit : x.toNat+raw.length ≤ lo) (small : lo ≤ 2^64) : ByteSource t x raw :=
  ⟨fun i lt => ch.read (r.read i lt),ch.resident r.data fit small⟩

structure Copying (img : ByteArray) (l : Part) (s : X86.State σ) (n : Nat) (vs : List Word)
    (i : Nat) (t : X86.State σ) : Prop where
  pos : Position img t (l.pc i) n vs
  keep : Keep s t [0,l.tmp]
  counter : gpr t 0 = l.cursor i

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem copyFree (l : Part) :
    4 ∉ [0,l.tmp] ∧ l.src ∉ [0,l.tmp] ∧ l.dst ∉ [0,l.tmp] := by cases l <;> decide

theorem Copying.addr (p : Copying img l origin n vs i s) :
    l.fromAddr s = bump (l.source origin) i :=
  Part.srcAddr p.counter (p.keep _ (copyFree l).2.1)

theorem Copying.target (p : Copying img l origin n vs i s) (e : Keep s t [l.tmp]) :
    l.toAddr t = bump (l.target origin) i := by
  have ax := e 0 (by cases l <;> decide)
  have dx := e l.dst (by cases l <;> decide)
  exact Part.dstAddr (ax.trans p.counter) (dx.trans (p.keep _ (copyFree l).2.2))

theorem Copying.keepNext (p : Copying img l origin n vs i s) (e : Keep s a [l.tmp])
    (st : gpr b = gpr a) (next : gpr t = setReg (gpr b) 0 (gpr b 0 + 1)) :
    Keep origin t [0,l.tmp] := by
  intro r ok
  have ne : r ≠ 0 := fun same => ok (by rw [same]; exact List.mem_cons_self)
  have free : r ∉ [l.tmp] := fun mem => ok (List.mem_cons_of_mem _ mem)
  rw [next,st]
  simp only [setReg,ne,↓reduceIte]
  exact (e r free).trans (p.keep r ok)

end Binary

end JobChannel.Broker.Linked
