import Harness.Proofs.Transfer.Code
import Harness.Proofs.Startup.Dispatch

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {n m i k : Nat} {js ks : List Reg}

structure Segment (s t : X86.State σ) (n i : Nat) (js : List Reg) : Prop where
  steps : Path s t n
  dest : Here t i
  mem : t.external = s.external
  frame : Keep s t js

theorem Edit.seg {r : Reg} {v : Word} (e : Edit s t i r v) : Segment s t 1 i [r] :=
  ⟨.cons e.step (.nil _),e.atNext,e.mem,fun j h => e.keep j (by simpa using h)⟩

theorem Same.seg (e : Same s t i) : Segment s t 1 i [] :=
  ⟨.cons e.step (.nil _),e.atNext,e.mem,fun j _ => e.keep j⟩

theorem Segment.append (a : Segment s t n i js) (b : Segment t u m k ks) :
    Segment s u (m+n) k (js ++ ks) := by
  refine ⟨a.steps.append b.steps,b.dest,b.mem.trans a.mem,fun j h => ?_⟩
  simp only [List.mem_append,not_or] at h
  exact (b.frame j h.2).trans (a.frame j h.1)

theorem Segment.frame_as (a : Segment s t n i js) (allow : js ⊆ ks) :
    Segment s t n i ks :=
  ⟨a.steps,a.dest,a.mem,fun j h => a.frame j (fun hj => h (allow hj))⟩

omit [Bindings] translation events [MemoryModel σ] in
theorem low32 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  simp

omit [Bindings] translation events [MemoryModel σ] in
theorem wide32 {n : Nat} (h : n < 2^32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show n < 2^64 by omega)]

def Scratch : List Reg := [0,1,2,6,7,8,9,10,11]

variable {p : Pipe} {a : Word} {b : Bytes}
structure Regs (p : Pipe) (s : X86.State σ) (a : Word) (left : Nat) : Prop where
  fd : gpr s 7 = BitVec.ofNat 64 p.fd
  buf : gpr s 6 = a
  left32 : dword s 8 = BitVec.ofNat 32 left
  mode : dword s 9 = if p.writes then 1 else 0
  zero : gpr s 10 = 0

omit [Bindings] translation events [MemoryModel σ] in
theorem Regs.keep (r : Regs p s a n) (h : Keep s t [0,1,2,11]) : Regs p t a n :=
  ⟨(h 7 (by decide)).trans r.fd,(h 6 (by decide)).trans r.buf,
   (h.dword 8 (by decide)).trans r.left32,(h.dword 9 (by decide)).trans r.mode,
   (h 10 (by decide)).trans r.zero⟩

end JobChannel.CoreTransfer
