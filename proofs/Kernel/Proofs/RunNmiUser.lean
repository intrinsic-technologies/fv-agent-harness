import Kernel.Proofs.RunNmiUserResume
import Kernel.Proofs.UserRunCheck
import Kernel.Proofs.UserRunPublic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions InterruptReplay
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 390000

variable {b c d start : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16}
variable {I : Invariant}

theorem entryRun (h : UserRun.Source i b) (atK : RunSecurity.At I w e sig start k b)
    (ret : UserRun.Retired w e sig k b i (deliveryCpu e sig k b))
    (ar : Arrival w e sig k b d o) (trip : Resume.RoundTrip w e sig k b d c o r) :
    RunEdge w e sig k b d o := by
  have f := (ret.preserved ar.world).frame.trans (ar.frame.mono fun p hp hit =>
    fixed_disjoint ar.world p hp (nicAsyncDmaMemory_subset_nicMemory ar.world.1.nicMmioBaseValid hit))
  refine ⟨?_,f,⟨ar.delivery.quiet.1,ar.delivery.quiet.2.1⟩,fun _ _ _ => ar.delivery.quiet.2.2,
    fun _ => ⟨c,r,trip⟩,?_⟩
  · intro zero
    rw [h.slot.user.cpl] at zero
    contradiction
  · intro y same back _
    obtain ⟨hd,ho⟩ := PlatformStepResult.next.inj (ar.edge.symm.trans ret.step.retire)
    rw [hd,ho]
    exact ret.forward atK (UserRun.payload_hidden ar.world) same back

structure UserRoundTrip (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b d c : PlatformState) (o r : StepObs) : Prop where
  trip : Resume.RoundTrip w e sig k b d c o r
  arrival : Arrival w e sig k b d o
  retired : UserRun.Retired w e sig k b i (deliveryCpu e sig k b)
  entry : UserRun.NmiEntry i e (raiseSignal (sig k) b) (deliveryCpu e sig k b)
  runEnter : RunEdge w e sig k b d o
  returning : let y := raiseSignal (sig (k+1)) d
              ReturningUser (bindAt e y) b.cpu (input e y)
  leave : Nmi.LiveServiced w e (raiseSignal (sig (k+1)) d) (userCpu e sig k b d) c r
  trackedLeave : Live.Tracked w e sig (k+1) d c r
  post : UserRun.Source i c
  pending : Resume.Pending c ↔ sig (k+1) = some .nmi
  consumes : Resume.Consumes sig k b (k+2) c

namespace UserRoundTrip
variable (h : UserRoundTrip i w e sig k b d c o r)
include h

theorem prepared : Prepared (bindAt e (raiseSignal (sig k) b))
    (input e (raiseSignal (sig k) b)) := h.arrival.source.prepared

theorem enterReplays : MacLog.Replays e (raiseSignal (sig k) b) := h.arrival.replays

theorem uniformLeave : Uniform e (raiseSignal (sig (k+1)) d) (userCpu e sig k b d) :=
  ReturningUser.uniform h.returning

theorem leaveReplays : MacLog.Replays e (raiseSignal (sig (k+1)) d) :=
  MacLog.Replays.unchanged h.uniformLeave.1 rfl

theorem modelEnter : BootPair.ModelReplay w e sig k b := Prepared.modelReplay h.prepared

theorem modelLeave : BootPair.ModelReplay w e sig (k+1) d := ReturningUser.modelReplay h.returning

theorem runLeave : RunEdge w e sig (k+1) d c r := .live h.trackedLeave

theorem ss : c.cpu.SS = uss := by rw [h.leave.cpu]; rfl

theorem flags : c.cpu.RFLAGS = expectedNmiSavedRflags b.cpu := by rw [h.leave.cpu]; rfl

theorem landing : d.cpu.CPL = 0 ∧ d.cpu.CR3 = b.cpu.CR3 := by
  rw [h.arrival.cpu]
  exact ⟨rfl,(raised_fields (sig k) b).2.2.2.2.2.2.2.1⟩

theorem handlerControl : RunControl d := by
  obtain ⟨hd,_⟩ := PlatformStepResult.next.inj (h.arrival.edge.symm.trans h.retired.step.retire)
  rw [hd]
  exact h.retired.control h.arrival.world

theorem checked (start : PlatformState) (src : UserRun.Source i b) :
    UserRun.Checked w e sig start k b i := by
  refine ⟨src,.inr ⟨_,h.retired⟩,h.modelEnter,?_⟩
  intro t step
  rw [← RunSecurity.bus_unique h.retired.step step]
  exact .inr h.entry

theorem frameInputs : Frame Inputs b.cpu.external c.cpu.external :=
  h.trip.restore.frame.mono fun _ hp => Inputs.stable h.arrival.world hp

theorem present (pre : Present b.cpu.external) : Present c.cpu.external :=
  fun p hp => (h.frameInputs p hp).symm ▸ pre p hp

theorem prior : Resume.Pending c → ∃ j < k+2, sig j = some .nmi :=
  fun p => ⟨k+1,Nat.lt_succ_self _,h.pending.mp p⟩

end UserRoundTrip

theorem userRoundTrip (h : UserRun.Source i b) (atK : RunSecurity.At I w e sig start k b)
    (pre : Service.Precise w b) (code : b.cpu.SS.is_code = some false)
    (data : b.cpu.SS.is_64bit_mode_data_segment = some false)
    (prior : Resume.Pending b → ∃ j < k, sig j = some .nmi)
    (take : UserRun.TakeNmi (input e (raiseSignal (sig k) b))) :
    ∃ d c o r, UserRoundTrip i w e sig k b d c o r := by
  let a := raiseSignal (sig k) b
  let d := (complete e a (deliveryCpu e sig k b)).1
  let o := (complete e a (deliveryCpu e sig k b)).2
  have hw := atK.boot.1
  have he := atK.boot.2.1
  have ar : Arrival w e sig k b d o := arrival hw (userSource h atK take) pre
  have back := ar.userReturn he h code data
  let y := raiseSignal (sig (k+1)) d
  let t := userCpu e sig k b d
  let c := (complete e y t).1
  let r := (complete e y t).2
  have u : Uniform e y t := ReturningUser.uniform back
  have bus : t.external = (input e y).external := rfl
  have dma : b.nic.cfg.dma = c6iMetalLayout.nicDma := atK.cfg.symm ▸ (entry atK.boot).dma
  have bar : b.nic.cfg.mmioBase = w.nicMmioBase := atK.cfg.symm ▸ (entry atK.boot).bar
  have lv : Nmi.LiveServiced w e y t c r :=
    ar.service dma bar u (.inr rfl) bus ⟨List.replicate 7 "load",rfl⟩
  have res := userResumes h (ar.saved.raise (sig (k+1))) lv
  have trip := ar.trip u lv bus rfl res
  have pending := ar.pending (c := c) (by rw [lv.cpu]; rfl)
  obtain ⟨_,ret,ent,_,_⟩ := h.nmi atK prior take
  exact ⟨d,c,o,r,trip,ar,ret,ent,entryRun h atK ret ar trip,back,lv,
    trackedLeave hw trip lv bus,userPost h ar back lv trip,pending,
    ⟨take.event,fun p => ⟨k+1,Nat.lt_succ_self _,Nat.lt_succ_self _,pending.mp p⟩⟩⟩

end Kernel.Proofs.Direct.RunNmi
