import Kernel.Proofs.UserRunInterval
import Kernel.Proofs.UserStateMapped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c d z : PlatformState} {i : Fin 16} {t : BusCpu} {o r : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem AtUser.mapped (src : AtUser w sig k i c) (hw : valid w)
    (e : PlatformEnv) (t : BusCpu) (same : t.external.ram = (raiseSignal (sig k) c).cpu.external)
    (va : Nat) (u : UInt8) :
    let d := (complete e (raiseSignal (sig k) c) t).1
    userMappedByte d.cpu.external va u i ↔ userMappedByte c.cpu.external va u i := by
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (raiseSignal (sig k) c).cpu.external t.external.ram := by
    rw [same]
    exact .refl _
  have service := (Service.precise (e := e) (t := t) hw
    (src.conditions.precise.raise (sig k)) cpu).1
  have eq := same.trans (raised_fields (sig k) c).2.2.2.2.1
  rw [eq] at service
  apply src.ready.slot.focus.value_frame
  exact service.mono fun _ hp hit =>
    hp.off_nic hw (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)

theorem AtUser.resumeMapped (src : AtUser w sig k i c)
    (trip : RunNmi.UserRoundTrip i w e sig k c d z o r) (va : Nat) (u : UInt8) :
    userMappedByte z.cpu.external va u i ↔ userMappedByte c.cpu.external va u i := by
  have hw := trip.arrival.world
  apply src.ready.slot.focus.value_frame
  apply trip.trip.restore.frame.mono
  intro p hp
  refine ⟨?_,fun hit => hp.off_nic hw (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩
  intro frame
  have bounds := hp.bounds
  change 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 at frame
  omega

theorem AtUser.linear (src : AtUser w sig k i c)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c)
    (pass : CanFetch e (raiseSignal (sig k) c))
    (decode : @UserInstr.PathReplay (bindAt e (raiseSignal (sig k) c)) i
      (fetchInput (input e (raiseSignal (sig k) c))))
    (run : let a := raiseSignal (sig k) c
           letI : Bindings := bindAt e a
           Fetch_And_Execute.run (fetchInput (input e a)) = some (.ok (),t))
    (user : t.CPL = 3) :
    let a := raiseSignal (sig k) c
    let u := normalExit (input e a) t
    let out := complete e a u
    Checked w e sig b k c i ∧ Retired w e sig k c i u ∧
      Transition w e sig b k c i out.1 out.2 ∧ AtUser w sig (k+1) i out.1 := by
  letI : Bindings := bindAt e (raiseSignal (sig k) c)
  obtain ⟨_,_,f,post⟩ := pathFetched decode
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (f.run.symm.trans run))
  have bus := (fetch_normal pass f).2
  have step := src.step p fun _ => decode
  have ret := step.checked.attempt.retired bus
  refine ⟨step.checked,ret,step.retired bus.retire,?_⟩
  have ok := post.1.1
  cases ok with
  | ok _ _ _ cs ctrl =>
    exact ret.user (at_prefix p) src (post.2.1 rfl) ctrl user (cs user) (post.1.2 trivial user)

end Kernel.Proofs.Direct.UserRun
