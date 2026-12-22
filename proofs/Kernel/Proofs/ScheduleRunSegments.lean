import Kernel.Proofs.ScheduleRunControl
import Kernel.Proofs.PrepJoinSegment
import Kernel.Proofs.UserInstrFull

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

def nullPc : DataReg → Addr
  | .ds => 0x2074fc | .es => 0x2074fe | .fs => 0x207500 | .gs => 0x207502

theorem null_encoded (d : DataReg) : Encoded (nullPc d) (PrepJoin.Seg.bytes d.index) := by
  cases d <;> decide +kernel

variable {s : BusCpu} {w : InitialWorld} {e : PlatformEnv} {a c : PlatformState}
variable {o : StepObs} {d : DataReg}

theorem null_role {σ : Type} {t : X86.State σ} (h : UserInstr.Segments t) (r : DataReg) :
    r.ready t := by
  cases r with
  | ds => exact ⟨h.dsRole.stack,h.dsRole.code,h.dsRole.data⟩
  | es => exact ⟨h.esRole.stack,h.esRole.code,h.esRole.data⟩
  | fs => exact ⟨h.fsRole.stack,h.fsRole.code,h.fsRole.data⟩
  | gs => exact ⟨h.gsRole.stack,h.gsRole.code,h.gsRole.data⟩

theorem null_step [inst : Bindings] (h : Input s) (pc : s.RIP = nullPc d)
    (ax : s.GPR[0] = 0) (roles : UserInstr.Segments s) :
    X86.Machine.step s = some (.next (d.result s)) := by
  have site : Encoded s.RIP (PrepJoin.Seg.bytes d.index) := pc.symm ▸ null_encoded d
  exact d.step h.armed (site.fetch h.code) site.low (by rw [ax]; rfl) (null_role roles d)

theorem null_effect [inst : Bindings] (h : Input s) (r : DataReg) :
    let t := r.result s
    t.RIP = s.RIP + 2 ∧ t.GPR = s.GPR ∧ t.RFLAGS = s.RFLAGS ∧ t.CR3 = s.CR3 ∧
    t.external = s.external ∧ t.traceEventsRev = s.traceEventsRev ∧
    t.DS = (r.setNull s).DS ∧ t.ES = (r.setNull s).ES ∧
    t.FS = (r.setNull s).FS ∧ t.GS = (r.setNull s).GS := by
  cases r <;> exact ⟨advancePC h.armed.ready _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem null_segments (h : UserInstr.Segments s) (r : DataReg) : UserInstr.Segments (r.result s) := by
  have valid (b : Bool) : UserInstr.ValidData (mkNullSeg b) :=
    ⟨rfl,fun bad => by cases bad⟩
  have zero : Get_Segment_Base (mkNullSeg true) = .ok 0 :=
    nullDataSegment_base (mkNullSeg true)
  have role (b : Bool) : UserInstr.Role (mkNullSeg b) b := ⟨rfl,rfl,rfl⟩
  cases r with
  | ds => exact ⟨valid false,h.es,h.fs,h.gs,h.fsBase,h.gsBase,role false,h.esRole,h.fsRole,h.gsRole⟩
  | es => exact ⟨h.ds,valid false,h.fs,h.gs,h.fsBase,h.gsBase,h.dsRole,role false,h.fsRole,h.gsRole⟩
  | fs => exact ⟨h.ds,h.es,valid true,h.gs,⟨0,zero⟩,h.gsBase,h.dsRole,h.esRole,role true,h.gsRole⟩
  | gs => exact ⟨h.ds,h.es,h.fs,valid true,h.fsBase,⟨0,zero⟩,h.dsRole,h.esRole,h.fsRole,role true⟩

theorem SlotCore.nullify [inst : Bindings] (h : SlotCore inst s) (r : DataReg) :
    SlotCore inst (r.result s) := by
  have m := h.machine
  cases r <;> refine ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,
    m.lma,m.cr3⟩,h.cs,h.code,h.mode,h.rpl,h.priv,h.debug,?_,h.mapping,h.stack⟩
  · intro b
    cases b
    · exact ⟨rfl,rfl⟩
    · exact h.seg true
  all_goals exact h.seg

structure NullAt (a : PlatformState) (d : DataReg) : Prop where
  pc : a.cpu.RIP = nullPc d
  ax : a.cpu.GPR[0] = 0
  seg : UserInstr.Segments a.cpu

theorem NullAt.uniform (h : NullAt a d) (cpu : @Input (bindAt e a) (input e a)) :
    InterruptReplay.Uniform e a (d.result (input e a)) := by
  letI : Bindings := bindAt e a
  have actual : BusStep e a (d.result (input e a)) :=
    null_step cpu h.pc h.ax (h.seg.transfer rfl rfl rfl rfl)
  refine InterruptReplay.leaveUniform actual (null_effect cpu d).2.2.2.2.1 ?_
  intro m st hf
  have alt := cpu.onRegion ⟨m,st,[],[]⟩ hf
  refine ⟨_,null_step alt h.pc h.ax (h.seg.transfer rfl rfl rfl rfl),
    (null_effect alt d).2.2.2.2.1,?_⟩
  cases d <;> rfl

variable [Kernel.Proofs.NetworkConfig]

theorem NullAt.service (h : NullAt a d) (ready : SlotModel.Ready w e a)
    (clear : ¬Resume.Pending a) :
    let t := d.result (input e a)
    Nmi.LiveServiced w e a t (complete e a t).1 (complete e a t).2 := by
  letI : Bindings := bindAt e a
  have cpu := ready.cpuInput clear
  have out := null_effect cpu d
  have bus := out.2.2.2.2.1
  exact SlotModel.liveService ready.world ready.precise ready.dma ready.bar
    (h.uniform cpu) ready.core.rpl (.inl (ready.core.nullify d).priv)
    (by rw [bus]; exact Frame.refl _) (by rw [bus]; rfl) (by rw [out.2.2.2.2.2.1]; exact .same)

theorem null_ready (h : SlotModel.Ready w e a)
    (svc : Nmi.LiveServiced w e a (d.result (input e a)) c o) :
    SlotModel.Ready w e c := by
  refine controls_ready h svc ?_ ?_ ?_
  · cases d <;> rfl
  · cases d <;> rfl
  · intro tick
    letI : Bindings := mkStepBindings e.staticBindings tick
    exact (h.atTime tick).nullify d

end Kernel.Proofs.Direct.Schedule
