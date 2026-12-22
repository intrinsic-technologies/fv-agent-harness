import Kernel.Proofs.Effects
import Kernel.Proofs.Resume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
variable {t : BusCpu} {d : Effect} {i : Nat} {sig : SignalSchedule}

def Issues (e : PlatformEnv) (b : PlatformState) (d : Effect) : Prop :=
  d.write.allowed ∧ ∃ t : BusCpu, BusStep e b t ∧ Realizes (input e b) t d

structure Retired (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState)
    (d : Effect) : Prop where
  pre : Boundary w e b
  post : Boundary w e c
  pending : c.cpu.Current_Event = b.cpu.Current_Event
  fixed : fixedPart c.cpu = fixedPart b.cpu
  result : view c = d.apply (view b)
  allowed : d.write.allowed
  log : storesAt e b = d.write.journal
  ram : retiredMemory e b = some c.cpu.external
  nic : c.nic = b.nic
  cursor : c.rxCursor = b.rxCursor
  safe : Ring0StepSafe e b

theorem Retired.frame (h : Retired w e b c d) :
    Frame (fun p => ¬ Workspace p) b.cpu.external c.cpu.external := by
  have hx : c.cpu.external = d.write.ram b.cpu.external := congrArg View.ram h.result
  rw [hx]
  exact Write.keep h.allowed _

theorem Retired.fixedMemory (h : Retired w e b c d) :
    Frame (Fixed w) b.cpu.external c.cpu.external :=
  h.frame.mono fun _ => Workspace.fixed h.pre.world

theorem Retired.store (h : Retired w e b c d) {p : Addr} {v : UInt8}
    (m : (p,v) ∈ storesAt e b) : Workspace p :=
  Write.dest h.allowed (h.log ▸ m)

omit [Kernel.Proofs.NetworkConfig] in
theorem Realizes.quiet (h : Realizes (input e b) t d) (hw : d.write.allowed)
    (hs : Service.Idle b t.external.ram (complete e b t)) :
    (complete e b t).2 = {} := by
  have pp := h.port.empty
  have wr : (complete e b t).2.uartWrites = [] := by
    change t.external.writesRev.reverse = []
    rw [h.bus,(Write.log hw _).2]; rfl
  have rd : (complete e b t).2.portReads = [] := pp.1
  have wt : (complete e b t).2.portWrites = [] := pp.2
  generalize ho : (complete e b t).2 = o at *
  have mm := hs.mmio
  have tx := hs.tx
  have rx := hs.rx
  have jr := hs.journal
  rw [ho] at mm tx rx jr
  cases o; simp_all only

theorem Issues.retire (h : Issues e b d) (hb : Boundary w e b) :
    ∃ c, Kernel.Proofs.Checked.Platform.step e b = .next c {} ∧ Retired w e b c d := by
  obtain ⟨hw,t,step,raw⟩ := h
  have mem : t.external.ram = d.write.ram b.cpu.external := by
    rw [raw.bus,Write.projection]; rfl
  have keep : Frame (fun p => ¬ Workspace p) b.cpu.external t.external.ram := by
    rw [mem]; exact Write.keep hw _
  have nic := keep.mono (fun p => Workspace.device hb.world (p := p))
  have hs := Service.idle (e := e) (t := t) hb.cold (hb.cold.support nic)
  have hc := Service.preserve (e := e) (t := t) hb.world hb.cold nic
  have fix : fixedPart (complete e b t).1.cpu = fixedPart b.cpu := raw.fixed
  have post := hb.advance hc fix (by rw [hs.ram]; exact keep)
    (by rw [hs.ram,mem]; exact d.write.present hb.present)
  refine ⟨_,?_,hb,post,congrArg (·.Current_Event) fix,fix,?_,hw,?_,?_,hs.nic,hs.cursor,?_⟩
  · rw [step.retire,raw.quiet hw hs]
  · change View.mk t.RIP t.GPR t.RFLAGS (complete e b t).1.cpu.external = _
    rw [raw.pc,raw.regs,raw.flags,hs.ram,mem]
    rfl
  · rw [step.stores,raw.bus,(Write.log hw _).1]
    change (d.write.journal.reverse ++ []).reverse = _
    simp
  · rw [hs.ram]; exact step.ram
  · apply step.safe
    · change ((input e b).CS.selector).extractLsb' 0 2 = _
      rw [hb.core.cs]; rfl
    · exact Or.inl (Eq.trans (congrArg (·.CPL) raw.fixed) hb.core.priv)

end Kernel.Proofs.Direct
