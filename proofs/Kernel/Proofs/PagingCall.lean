import Kernel.Proofs.PagingEntry
import Kernel.Proofs.SlotInit

namespace Kernel.Proofs.Direct.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {s : Fin 16} {x y z t : View} {k : Nat}

def outside (k : Nat) (a : Addr) : Prop :=
  ¬ Window 0x123ff90 48 a ∧ ∀ i : Fin 16, i.val < k → ¬ SlotInit.pages i a

def next (k : Nat) : Addr := if k = 16 then 0x2089ce else 0x2089c0

structure Loop (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = next k
  bx : y.regs[3] = bump k
  sp : y.regs[4] = 0x123ffc0
  bp : y.regs[5] = 0x123ffd0
  keep : upper x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  src : SlotInit.Source y.ram
  data : ∀ i : Fin 16, i.val < k → SlotInit.Installed i y.ram
  frame : Frame (outside k) (install (saved x)) y.ram

theorem start_source (c : Caller x) : SlotInit.Source (install (saved x)) := by
  have f : Frame (fun a => ¬Window 0x123ffc0 32 a) x.ram (saved x) := by
    direct_frame [saved]
  have pt := c.boot.keep (f.mono fun p h => by have := h.area; unfold BootPT.area at this; unfold Window; omega)
  refine LayoutWords.source ?_ (install_ready pt) (installed _)
  apply c.layout.frame
  refine Frame.trans (f.mono ?_) ((install_frame _).mono ?_)
  · intro p h; unfold inData at h; unfold Window; omega
  · intro p h q
    have := q.bounds
    unfold inData at h
    omega

theorem Started.beginLoop (h : Started x y) (c : Caller x) : Loop x 0 y :=
  ⟨h.pc,h.bx,h.sp,h.bp,h.keep,h.flags,by rw [h.ram]; exact start_source c,
    fun _ lt => by omega,by rw [h.ram]; exact Frame.refl _⟩

structure Called (s : Fin 16) (y z : View) : Prop where
  input : SlotInit.Caller s z
  regs : KeepsRegs [4,7] y.regs z.regs
  flags : z.flags = y.flags
  mem : z.ram = memStore y.ram 0x123ffb8 0x2089c7#64

theorem call (hk : k < 16) (h : Loop x k y) : Cert 2 y (Called ⟨k,hk⟩ y) := by
  have pc : y.pc = 0x2089c0 := h.pc.trans (by simp [next,Nat.ne_of_lt hk])
  have mov := SlotInit.move_low (k := k) (by omega)
  apply Cert.atPc pc
  paging_call [h.bx,h.sp,mov]
  apply Cert.done
  simp only [h.sp]
  refine ⟨⟨rfl,?_,?_,h.src.frame ?_,word64_at _ _ _⟩,?_,rfl,rfl⟩
  · simp
  · simp
  · unfold SlotInit.stable
    direct_frame []
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

theorem CallFrame (hk : k < 16) (c : Called ⟨k,hk⟩ y z) (r : SlotInit.Post ⟨k,hk⟩ z t) :
    Frame (fun p => ¬Window 0x123ff90 48 p ∧ ¬SlotInit.pages ⟨k,hk⟩ p) y.ram t.ram := by
  apply Frame.trans _ (r.mem.mono ?_)
  · rw [c.mem]; direct_frame []
  · intro a ha
    refine ⟨ha.2,?_⟩
    have := ha.1
    unfold Window at this ⊢
    omega

theorem update (hk : k < 16) (h : Loop x k y) (c : Called ⟨k,hk⟩ y z)
    (r : SlotInit.Post ⟨k,hk⟩ z t) :
    (∀ i : Fin 16, i.val < k+1 → SlotInit.Installed i t.ram) ∧
    Frame (outside (k+1)) (install (saved x)) t.ram := by
  have fr := CallFrame hk c r
  constructor
  · intro i lt
    by_cases eq : i = ⟨k,hk⟩
    · subst i; exact r.tables
    have unequal : i.val ≠ k := fun q => eq (Fin.ext q)
    apply (h.data i (by omega)).frame
    refine fr.mono fun a ha => ⟨?_,disjoint eq ha⟩
    have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at ha
    unfold Window
    omega
  · refine Frame.trans (h.frame.mono ?_) (fr.mono ?_)
    · exact fun _ ha => ⟨ha.1,fun i hi => ha.2 i (by omega)⟩
    · exact fun _ ha => ⟨ha.1,ha.2 ⟨k,hk⟩ (by simp)⟩

end Kernel.Proofs.Direct.Paging
