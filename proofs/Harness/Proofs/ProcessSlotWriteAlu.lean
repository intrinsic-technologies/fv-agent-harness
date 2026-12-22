import Harness.Proofs.ProcessSlotWriteAluGuest
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (pin input bindAt)
open Kernel.Proofs.Direct.UserStepBus (WriteAlu WriteAluBus busStep_of_step)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

theorem writeAluLoad (n : Nat) {home : Window.Home} {live : Window.Present}
    {s : Virtual.Cpu home live} {x : PlatformState} {p : Fin 16} {known : Nat → Bool}
    (agree : Agree p known s x) {a : BitVec 64} (mapped : Window.Span live a.toNat (n / 8))
    (span : SlotSpan) :
    memLoad s.external a n =
      memLoad (Kernel.Spec.Machine.View.mk (a := slotSpace p live) x.cpu.external) a n := by
  apply memLoad_congr
  intro k hk
  have m := mapped k hk
  have g := agree.bytes _ m
  have small : a.toNat + k < 2^64 := by
    have := m.2.1
    unfold Window.startVA Window.extent at this
    omega
  have ofn : BitVec.ofNat 64 (a.toNat + k) = a + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt small]
  rw [ofn] at g
  show PhysicalMemory.read s.external (a + BitVec.ofNat 64 k) =
    ((slotSpace p live).vaToPa (a + BitVec.ofNat 64 k)).bind (fun pa => x.cpu.external[pa]?)
  rw [g, span p (a := a) (len := n / 8) mapped k hk]
  rfl

theorem writeAluStepOfBus (physical : WriteAluBus) (span : SlotSpan) (store : StoreStep) :
    WriteAluStep := by
  intro home live guest w e sig b j p s t known op rex hrex am hv hx hb boot cov user step
    event clear root mapped ready agree code pre gstep
  let x := steppedWith e sig b j
  obtain ⟨armed,h⟩ := armedAt boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  obtain ⟨grip,ggpr,gzmm,gmx,gflags,gram⟩ :=
    writeAluGuest op rex hrex am hv hx hb ready code pre gstep
  let a := am.addr s (offsetBy s.RIP (3 + am.tail.length))
  have data : Window.Span live a.toNat 8 := pre.write.safe
  have lin : am.addrAt (input e x) (3 + am.tail.length) = a := by
    show am.addr (input e x) (BitVec.add (input e x).RIP (BitVec.ofNat 64 (3 + am.tail.length))) = a
    rw [← rb.rip]
    exact (rb.addr am _).symm
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,fixed,quiet,rip,gpr,zmm,mx,flags,ram,_⟩ := physical
    (inst := bindAt e x) (live := live) (i := p) (input e x) (slotSpace p live)
    op rex hrex am hv hx hb armed
    (by
      intro q hq
      show (PhysicalMemory.read (raiseSignal (sig j) (traceWith e sig b j)).cpu.external q).isSome = true
      rw [raise_external]
      exact backed q hq)
    (by split
        · exact h.ssCode
        · show x.cpu.DS.is_code.isSome = true
          rw [h.segments.dsRole.code]; rfl)
    (by split
        · exact h.ssData
        · show x.cpu.DS.is_64bit_mode_data_segment.isSome = true
          rw [h.segments.dsRole.data]; rfl)
    (by split
        · show x.cpu.SS.is_stack.isSome = true
          rw [h.roles.stack]; rfl
        · show x.cpu.DS.is_stack.isSome = true
          rw [h.segments.dsRole.stack]; rfl)
    (by rw [← rb.rip]; exact codeIn_bus (st := e.uartStatus x.stepNum) ax code)
    (by rw [lin]; exact data)
    (by rw [lin]; exact span p (a := a) (len := 8) data)
  let mem := Kernel.Spec.Machine.View.mk (a := slotSpace p live) (input e x).external.ram
  have old : memLoad s.external a 64 = memLoad mem a 64 := writeAluLoad 64 ax (a := a) data span
  rw [lin,← old] at flags ram
  rw [← rb.writeAluWord op rex (memLoad s.external a 64)] at ram
  have regs : RegAgree (writeAluAfter op known) t u := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [grip,rip,← rb.rip]; rfl
    · intro k
      rw [ggpr,gpr]
      exact rb.gpr k
    · intro k hk
      rw [gflags,flags]
      exact rb.writeAluFlags op rex (memLoad s.external a 64) k hk
    · intro k
      rw [gzmm,zmm]
      exact rb.xmm k
    · rw [gmx,mx]
      exact rb.mxcsr
  exact store (busStep_of_step (e := e) (b := x) bus) fixed quiet regs gram ram
    boot cov user step root mapped agree

theorem writeAluTransportOfStep (sim : WriteAluStep) : WriteAluTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  obtain ⟨op,rex,am,hrex,hv,hx,hb',rfl,pre,le⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]; exact hb
  obtain ⟨u,c,r,m,a⟩ := sim (guest := guest) op rex hrex am hv hx hb' boot cov user step event
    clear root mapped ready agree code pre gstep
  exact ⟨u,c,r,m,a.mono le⟩

end Harness.Proofs.ProcessSlotTransport
