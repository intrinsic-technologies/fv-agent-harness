import Kernel.Proofs.ProcRecoveryLoadDestination

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout
open UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def offCopy (i : Fin 16) (s p : Addr) := Load.offLookup s p ∧ ¬ data i p

structure Transfer (i : Fin 16) (s : Addr) (m t : Ram) : Prop where
  frame : Frame (offCopy i s) m t
  back : UserRun.SlotBacked t i

structure Copied (i : Fin 16) (s done count : Addr) (z : View) : Prop extends Cursor i s done z where
  pc : z.pc = 0x206399
  bytes : z.regs[3] = count

structure Progress (i : Fin 16) (s done : Addr) (y z : View) : Prop extends CopyHead i s done z where
  change : Transfer i s y.ram z.ram

variable {i : Fin 16} {s src info d ret done count : Addr} {n : Nat}
  {x y z : View} {m t q u : Ram}

theorem Caller.scratchFrame (h : Caller i s src info x) (m : Ram) (ret : Addr) :
    Frame (Load.offLookup s) m (pushed s ret m) := by
  have := h.low
  refine (h.pushFrame m ret).mono ?_
  intro p a b
  unfold Load.offLookup Window at a
  unfold Window at b
  omega

theorem Caller.scratchBack (h : Caller i s src info x) (fr : Frame (Load.offLookup s) m t)
    (back : UserRun.SlotBacked m i) : UserRun.SlotBacked t i := by
  intro p hp
  have lo : 47 * 2^30 ≤ p.toNat := Nat.le_trans (c6iMetalLayout_slotBounds i).1 hp.1
  have := h.stack
  have := h.dest
  have := h.high
  rw [fr p (by unfold Load.offLookup Window; omega)]
  exact back p hp

theorem transfer (h : Caller i s src info x) (a : Destination i d n)
    (fr : Frame (Load.offLookup s) m t) (mem : q = pushed s ret t)
    (dst : Frame (HighCopy.outside (s-128) d n) q u)
    (keep : ∀ p, (peek q p).isSome → (peek u p).isSome)
    (back : UserRun.SlotBacked m i) : Transfer i s m u := by
  have initial : Frame (Load.offLookup s) m q := by rw [mem]; exact fr.trans (h.scratchFrame _ _)
  have : (s-128).toNat = s.toNat-128 := h.below 128 (by decide)
  refine ⟨(initial.mono (fun _ b => b.1)).trans (dst.mono ?_),
    fun p hp => keep _ (h.scratchBack initial back p hp)⟩
  rintro p ⟨stack,cell⟩
  refine ⟨?_,?_⟩
  · have := a.lo
    have := a.hi
    unfold data Window at cell
    unfold Window
    omega
  · unfold Load.offLookup Window at stack
    unfold Window
    omega

theorem Transfer.trans (a : Transfer i s m t) (b : Transfer i s t u) : Transfer i s m u :=
  ⟨a.frame.trans b.frame,b.back⟩

theorem Transfer.nested (h : Caller i s src info x) (a : Transfer i s m t) :
    Frame (Load.nested i s) m t := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  refine a.frame.mono ?_
  intro p b
  unfold Load.nested outside data Window at b
  unfold offCopy Load.offLookup data Window
  omega

theorem Transfer.tables (h : Caller i s src info x) (a : Transfer i s m t) :
    Frame UserState.Protected m t := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  refine a.frame.mono ?_
  intro p b
  unfold UserState.Protected BootPT.area Descriptors.Area at b
  unfold offCopy Load.offLookup data Window
  omega

theorem Transfer.space (h : Caller i s src info x) (a : Transfer i s m t) (b : Space i m) :
    Space i t := by
  refine ⟨b.layout.frame (a.frame.mono ?_),
    b.tree.frame ((a.tables h).mono (fun p q => .inl (UserState.pages_area i p q))),a.back⟩
  intro p q
  have := h.low
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  unfold layoutArea Window at q
  unfold offCopy Load.offLookup data Window
  omega

theorem stepBack (c : Copied i s done count z) :
    Cert 4 z (fun u => CopyHead i s (done+count) u ∧ u.ram = z.ram) := by
  apply Cert.atPc c.pc
  reg_step ip206399 with [c.progress,c.bytes]
  reg_step ip20639c with [PrepCert.Form.immByte,PrepParams.byteWrite,shortReg]
  reg_step ip20639e with [PrepCert.Form.testBytes,Kernel.Proofs.KernelObjects.ElfLoader.setWidth8_mergeGPR8]
  direct_jcc32 ip2063a0 to 0x2064d3 else 0x2063a6
  apply Cert.done
  refine ⟨⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩,rfl⟩
  · simpa using c.sp
  · simpa using c.bp
  · simpa using c.proc
  · simp
  · rfl

end Kernel.Proofs.Direct.ProcRecovery.Load
