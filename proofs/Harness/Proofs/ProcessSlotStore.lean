import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.Virtual.Data

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input)
open JobChannel.Startup
open Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {home : Window.Home} {live : Window.Present}

theorem slotBase_eq (p : Fin 16) (v : Nat) :
    Window.base (Window.home (Window.large.1 p)) v = slotByte p v := by
  have eq : (Window.home (Window.large.1 p)).data * 4096 =
      (c6iMetalLayout.slotBase p).toNat := (Window.large.1 p).2.2.2.1
  unfold Window.base RingThree.word slotByte
  rw [eq, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem slotSpan : SlotSpan := by
  intro live p a len mapped k hk
  have low : Window.startVA ≤ a.toNat := (mapped 0 (by omega)).1
  unfold slotSpace
  rw [Window.reaches_byte (v := a) _ mapped hk, slotBase_eq]
  unfold slotByte
  rw [show a.toNat + k - Window.startVA = a.toNat - Window.startVA + k by omega,
    BitVec.ofNat_add, BitVec.add_assoc]

private theorem store_read {home' : Window.Home} {n : Nat} {q : BitVec 64}
    (hq : Window.IsMapped live q.toNat) (a : BitVec 64) (v : BitVec n)
    (m : Virtual.Slot home live) (m' : Virtual.Slot home' live)
    (before : PhysicalMemory.read m q = PhysicalMemory.read m' q) :
    PhysicalMemory.read (memStore m a v) q = PhysicalMemory.read (memStore m' a v) q := by
  unfold memStore
  generalize List.range (n / 8) = indices
  induction indices generalizing m m' with
  | nil => exact before
  | cons k ks ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    by_cases h : a + BitVec.ofNat 64 k = q
    · rw [h, Virtual.read_written _ _ _ hq, Virtual.read_written _ _ _ hq]
    · rw [Virtual.read_other _ _ _ _ h, Virtual.read_other _ _ _ _ h, before]

private theorem retire {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {t : Virtual.Cpu home live}
    {next : Nat → Bool} {u : Kernel.Proofs.Direct.BusCpu}
    (bus : Kernel.Proofs.Direct.BusStep e (steppedWith e sig b j) u)
    (fixed : fixedPart u = fixedPart (input e (steppedWith e sig b j)))
    (quiet : Kernel.Proofs.Direct.IRQ.Quiet u)
    (regs : RegAgree next t u)
    (boot : Kernel.Spec.Guarantees.Booted pin w e b)
    (cov : CoveredPrefix e sig b (j+1))
    (user : User (traceWith e sig b) j p)
    (step : UserStep e sig (traceWith e sig b) p j)
    (root : (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p)
    (mapped : WindowMapped live p (traceWith e sig b j).cpu.external)
    (bytes : ∀ v, Window.IsMapped live v →
      PhysicalMemory.read t.external (BitVec.ofNat 64 v) =
        PhysicalMemory.read u.external.ram (slotByte p v)) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p next t (traceWith e sig b (j+1)) := by
  let x := steppedWith e sig b j
  obtain ⟨cpu,slot⟩ := next_of_bus step bus
  have keep := user_of_fixed (u := input e x) (c := x.cpu) rfl cpu fixed
  have r : x.cpu.CR3 = (traceWith e sig b j).cpu.CR3 := raise_CR3 _ _
  have hcpl : x.cpu.CPL = (traceWith e sig b j).cpu.CPL := raise_CPL _ _
  refine ⟨⟨?_,?_⟩,?_,?_,?_,regs.unbus cpu,?_⟩
  · rw [keep.1, hcpl]; exact user.1
  · show c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b (j+1)).cpu.CR3 = some p
    rw [keep.2, r]
    exact user.2
  · rw [← cpu]
    exact ⟨quiet.movss,quiet.singleStep,quiet.tf,quiet.rf,quiet.repeatClear⟩
  · rw [keep.2, r, root]
  · intro v hv
    exact (Kernel.Proofs.Direct.ProcessBoundary.byteAddress boot cov user p v true _).mpr
      (mapped v hv)
  · intro v hv
    rw [slot _ (userByteAddress_in_slot (mapped v hv))]
    exact bytes v hv

theorem stepOfRaw : RawStep := by
  intro home live w e sig b j p s t known next u bus fixed quiet regs guestRam busRam
    boot cov user step root mapped agree
  apply retire bus fixed quiet regs boot cov user step root mapped
  intro q hq
  rw [guestRam,busRam]
  exact (agree.raise (sig j)).bytes q hq

theorem storeStep : StoreStep := by
  intro home live w e sig b j p s t known next u n a v bus fixed quiet regs guestRam busRam
    boot cov user step root mapped agree
  apply retire bus fixed quiet regs boot cov user step root mapped
  intro q hq
  have small : q < 2^64 := by
    have := hq.2.1
    unfold Window.startVA Window.extent at this
    omega
  have eq : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have hv : Window.IsMapped live (BitVec.ofNat 64 q).toNat := by rw [eq]; exact hq
  have hit : (slotSpace p live).vaToPa (BitVec.ofNat 64 q) = some (slotByte p q) :=
    Window.translates.mpr ⟨hv, by rw [eq]; exact slotBase_eq p q⟩
  let m : Kernel.Spec.Machine.View (slotSpace p live) := ⟨(steppedWith e sig b j).cpu.external⟩
  have before : PhysicalMemory.read s.external (BitVec.ofNat 64 q) =
      PhysicalMemory.read m (BitVec.ofNat 64 q) := by
    rw [mapped_read _ hit]
    exact (agree.raise (sig j)).bytes q hq
  have both := store_read hv a v s.external m before
  rw [mapped_read (memStore m a v) hit] at both
  rw [guestRam,busRam]
  exact both

private theorem indexBound (g : Fin 16) : (BitVec.ofNat 5 g.val).toNat = g.val := by
  simp only [BitVec.toNat_ofNat]
  omega

theorem pureStoreRegs : PureStoreRegs := by
  intro home live known s t x u E a len pre gh footprint rip gpr flags xmm csr
  letI := Virtual.layout home live
  refine ⟨gh.rip.trans rip.symm,?_,?_,?_,?_⟩
  · intro g
    have h := gh.agrees.agree (.reg (BitVec.ofNat 5 g.val)) (by simp [footprint]) rfl
    simp only [Component.Agrees, gprIndex, Fin.getElem_fin, indexBound] at h
    rw [h, gpr]
    exact pre.gpr g
  · intro i hi
    rw [flags]
    refine Eq.trans ?_ (pre.flags i hi)
    have h := gh.agrees.agree .flags (by simp [footprint]) rfl
    unfold Component.Agrees StatusFlags.ofRFLAGS at h
    simp only [StatusFlags.mk.injEq] at h
    have bits := hi.1
    simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bits
    rcases bits with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · have d := gh.agrees.agree .df (by simp [footprint]) rfl
      unfold Component.Agrees dfBit at d
      simpa using congrArg (fun v : BitVec 1 => v.getLsbD 0) d
    · exact h.2.2.2.2.2
  · intro g
    have h := gh.agrees.agree (.xmm (BitVec.ofNat 5 g.val)) (by simp [footprint]) rfl
    simp only [Component.Agrees, xmmIndex, Fin.getElem_fin, indexBound] at h
    rw [h, xmm]
    exact pre.xmm g
  · have h : t.MXCSR = s.MXCSR := gh.agrees.agree .mxcsr (by simp [footprint]) rfl
    exact h.trans (pre.mxcsr.trans csr.symm)

end Harness.Proofs.ProcessSlotTransport
