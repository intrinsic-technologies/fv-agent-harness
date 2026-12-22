import Kernel.Proofs.PrepNmiPause

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {early : Bool} {x y : Cpu} {s : GrubBoot.State}

omit [Kernel.Proofs.NetworkConfig] in
theorem normal_eq (rep : x.Repeat_String_Operation = false) (rf : x.RFLAGS.extractLsb' 16 1 = 0) :
    Normal x = x := by
  have cleanFlags : clearResumeFlag x = x := by
    change {x with RFLAGS := clean x.RFLAGS} = x
    rw [clean_eq rf]
  unfold Normal
  rw [cleanFlags,clearRep_eq rep]

omit [Kernel.Proofs.NetworkConfig] in
theorem resume_kind (early : Bool) (s : GrubBoot.State) (a b : Option AsyncSignal) :
    let t := (resume s (pause early a s) b).cpu
    t.Current_Event = .No_Event ∨ t.Current_Event = .Interrupt_Event ∨ t.Current_Event = .NMI_Event := by
  rcases b with _ | (_ | _)
  · exact .inl rfl
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem resume_rep (early : Bool) (s : GrubBoot.State) (a b : Option AsyncSignal) :
    (resume s (pause early a s) b).cpu.Repeat_String_Operation = false := by
  rcases b with _ | (_ | _) <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem return_rsp (x y : Cpu) : regRsp (Normal (returnedCpu x y)) = regRsp (Normal x) := by
  change (Vector.set y.GPR 4 (regRsp x))[4] = regRsp x
  simp

section
variable [inst : Bindings]

theorem Paused.before_raise (a : Option AsyncSignal) (p : Paused early (raiseCpuSignal a x) y) :
    Paused early x y := by
  rcases a with _ | (_ | _) <;>
    exact ⟨p.armed,p.code,p.handler,⟨⟨p.restore.saved.rip,p.restore.saved.cs,p.restore.saved.flags,
      p.restore.saved.rsp,p.restore.saved.ss⟩,p.restore.cs,p.restore.ss,p.restore.text,
      p.restore.flags,p.restore.sp⟩,p.masked,p.rip,p.block⟩

theorem Paused.return_core (p : Paused early x y) :
    PrepRam.Core inst (Normal (returnedCpu x y)) := by
  let z := Normal (returnedCpu x y)
  have ss : z.SS = y.SS := p.handler.ss.symm
  have hc : PrepRam.Core inst y := p.armed.model
  let m := hc.machine
  change PrepRam.Core inst z
  refine ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    hc.cs,hc.priv,hc.debug,?_,?_,hc.root,hc.tables⟩
  · intro v
    rw [ss]
    exact hc.seg v
  · rw [ss]
    exact hc.stack

theorem Paused.restart (p : Paused early x y) (h : Start early x) (back : Backed early y.external) :
    Start early (returnedCpu x y) := by
  let t := p.handler.tables
  let q := p.armed.ready
  have flags : (Normal (returnedCpu x y)).RFLAGS = (Normal x).RFLAGS := clean_saved x
  have ctx : Context early (Normal (returnedCpu x y)) := by
    refine ⟨⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,back,rfl,p.handler.vmx,?_,?_,?_⟩
    · rw [flags]
      exact h.ctx.nt
    · rw [flags]
      exact h.ctx.vm
    · rw [return_rsp]
      exact h.ctx.rsp
  refine ⟨p.code,ctx,⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
    ?_,?_,rfl,q.msr⟩,p.armed.cpu.aet,?_,rfl,h.text⟩
  · change Prelude.RFLAGS.TrapFlagClear (Normal (returnedCpu x y)).RFLAGS
    rw [flags]
    exact h.run.tf
  · exact ⟨clean_zero _⟩
  · unfold interruptFlag
    rw [flags]
    exact h.masked

theorem Start.renew (h : Start early s.cpu) (hc : PrepRam.Core inst (Normal s.cpu))
    (a b : Option AsyncSignal) :
    let u := resume s (pause early a s) b
    Start early u.cpu ∧ PrepRam.Core inst (Normal u.cpu) := by
  have p := ((h.raise a).paused (core_raise (core_raw hc) a)).raise b
  have q := Paused.before_raise (x := s.cpu) a p
  have hb : Backed early (pause early a s).cpu.external := by
    rw [pause_ram]
    exact h.ctx.backed.pushed s.cpu
  have back : Backed early (raiseCpuSignal b (pause early a s).cpu).external := by
    rcases b with _ | (_ | _) <;> exact hb
  exact ⟨q.restart h back,q.return_core⟩

end

variable {e : PlatformEnv} {hw : GrubBoot.Hardware} {w : InitialWorld}
variable {l : GrubBoot.Loader} {original : Ram}

def AtTime (e : PlatformEnv) (hw : GrubBoot.Hardware) (x : Cpu) : Prop :=
  ∀ (p : GrubBoot.Pci) (k : Nat), PrepRam.Core (GrubBoot.bindings e hw p k) x

theorem Start.scheduled (h : Start early s.cpu) (he : EnvValid c6iMetalLayout e)
    (hc : AtTime e hw (Normal s.cpu)) (safe : PrepPlan.Safe w l original s)
    (active : GrubBoot.terminal s = false) (a b : Option AsyncSignal)
    (pending : (raiseCpuSignal a s.cpu).Current_Event = .NMI_Event) :
    let d := pause early a s
    let u := resume s d b
    PrepPlan.Move e hw a s d ∧ PrepPlan.Safe w l original d ∧
    PrepPlan.Move e hw b d u ∧ PrepPlan.Safe w l original u ∧
    Start early u.cpu ∧ AtTime e hw (Normal u.cpu) := by
  let d := pause early a s
  have hd := pause_safe safe early a
  have renew (p : GrubBoot.Pci) (k : Nat) :=
    h.renew (inst := GrubBoot.bindings e hw p k) (hc p k) a b
  refine ⟨pause_move early a active ?_,hd,resume_move b (pause_active early a s) ?_,
    resume_safe safe hd b,(renew s.pci s.index).1,fun p k => (renew p k).2⟩
  · letI := GrubBoot.bindings e hw s.pci s.index
    exact h.deliver (hc s.pci s.index) a pending
  · letI := GrubBoot.bindings e hw d.pci d.index
    exact h.retire (hc d.pci d.index) (Buffer.ordered he hw d.pci d.index) a b

end Kernel.Proofs.Direct.PrepNmi
