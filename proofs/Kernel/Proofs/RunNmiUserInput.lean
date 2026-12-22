import Kernel.Proofs.RunNmiPair
import Kernel.Proofs.UserRunDelivery
import Kernel.Proofs.BootContinuationInterrupt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions InterruptReplay
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {a b c d start : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16}
variable {I : Invariant} {s : BusCpu} {seg : Segment} {role : Bool}

theorem userSource (h : UserRun.Source i b) (atK : RunSecurity.At I w e sig start k b)
    (take : UserRun.TakeNmi (input e (raiseSignal (sig k) b))) :
    Source e (raiseSignal (sig k) b) := by
  have p := h.raise (sig k)
  refine ⟨(p.delivered atK.boot.2.1 take).prepared,?_,p.target,p.vm,?_⟩
  · rw [(raised_fields (sig k) b).2.2.2.2.1]
    exact (boot_immutable atK.boot).frame (atK.intact.frame.mono fun _ hp => .inl hp)
  · intro j
    cases j
    · change (raiseSignal (sig k) b).cpu.DS.is_code.isSome ∧
        (raiseSignal (sig k) b).cpu.DS.is_64bit_mode_data_segment.isSome
      rw [p.segments.dsRole.code,p.segments.dsRole.data]
      exact ⟨rfl,rfl⟩
    · exact ⟨p.ssCode,p.ssData⟩

theorem Arrival.userReturn (ar : Arrival w e sig k b d o) (he : EnvValid c6iMetalLayout e)
    (h : UserRun.Source i b) (code : b.cpu.SS.is_code = some false)
    (data : b.cpu.SS.is_64bit_mode_data_segment = some false) :
    let y := raiseSignal (sig (k+1)) d
    ReturningUser (bindAt e y) b.cpu (input e y) := by
  let y := raiseSignal (sig (k+1)) d
  have regs := ar.saved.raise (sig (k+1))
  have g := h.segments
  have z : Segments y.cpu := regs.data ⟨g.ds,g.es,g.fs,g.gs,g.fsBase,g.gsBase⟩
  refine ⟨ar.handler he,h.roles.cs,h.roles.ss,?_,⟨z.ds,z.es,z.fs,z.gs,z.fsBase,z.gsBase⟩⟩
  change DescriptorRead.loaded y.cpu.SS 0x23 0x00cff3000000ffff = uss
  rw [regs.ss,h.slot.user.cpl]
  change DescriptorRead.loaded (nullStack b.cpu.SS) 0x23 0x00cff3000000ffff = uss
  unfold DescriptorRead.loaded nullStack
  rw [code,data,h.roles.stack]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem filteredRole (v : ValidData seg) (g : UserInstr.Role seg role) :
    UserInstr.Role (filtered seg) role := by
  rcases v.result.2 with ⟨eq,_⟩|eq
  · rw [eq]; exact g
  · rw [eq]; exact ⟨g.code,g.stack,g.data⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem basedRole (v : ValidData seg) (g : UserInstr.Role seg role) :
    UserInstr.Role (based seg) role := by
  unfold based
  split
  · exact ⟨g.code,g.stack,g.data⟩
  · exact filteredRole v g

omit [Kernel.Proofs.NetworkConfig] in
theorem invalidateSegments (g : UserInstr.Segments s) : UserInstr.Segments (invalidate s) := by
  have a : Segments s := ⟨g.ds,g.es,g.fs,g.gs,g.fsBase,g.gsBase⟩
  have v := a.invalidate
  exact ⟨v.ds,v.es,v.fs,v.gs,v.fsBase,v.gsBase,filteredRole a.ds g.dsRole,
    filteredRole a.es g.esRole,basedRole a.fs g.fsRole,basedRole a.gs g.gsRole⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem userProtected (hw : valid w) (trip : Resume.RoundTrip w e sig k b d c o r) :
    Frame UserState.Protected b.cpu.external c.cpu.external := by
  apply UserRun.protected_frame (i := 0)
  apply trip.restore.frame.mono
  intro p hp
  have keep := UserRun.stable_away hw hp
  exact ⟨keep.1.2.2,fun hit => keep.2 (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem userMemory (hw : valid w) (trip : Resume.RoundTrip w e sig k b d c o r)
    (h : UserRun.UserMemory b.cpu.external) (back : InterruptFrame.Backed c.cpu.external) :
    UserRun.UserMemory c.cpu.external := by
  have hf := userProtected hw trip
  refine ⟨h.holes.keep (hf.mono fun _ hp => .inl hp),
    h.installed.frame (hf.mono fun _ hp => UserFault.visible_protected (i := 0) (.inr (.inr hp))),
    h.trap.frame ?_,back,fun j => (h.slots j).frame ?_⟩
  · apply trip.restore.frame.mono
    intro p hp
    refine ⟨?_,fun hit => UserRun.trap_off_nic hw hp
      (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩
    change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at hp
    rw [InterruptFrame.inside]
    omega
  · apply trip.restore.frame.mono
    intro p hp
    refine ⟨?_,fun hit => RunSecurity.nic_outside_slot hw
      (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit) j hp⟩
    have high := Nat.le_trans (c6iMetalLayout_slotBounds j).1 hp.1
    rw [InterruptFrame.inside]
    omega

end Kernel.Proofs.Direct.RunNmi
