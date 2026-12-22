import Harness.Proofs.ToolsSharedExecution
import Harness.Proofs.ToolsKernelCalls

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform
open ToolsEffects
open _root_.JobChannel.Harness.Workspace (Attempt Request)
variable {r : KernelRun} {j k l n : Nat} {s t u : CPU} {p p' : Fin 16}
  {f : Frame} {tool : Tool} {q : Resources} {xs initial : List Nat}
  {pre : List KernelOp} {req : Request}

inductive Segment (r : KernelRun) : Nat → Fin 16 → CPU → Nat → Fin 16 → CPU → Prop
  | localSteps {j k n : Nat} {p : Fin 16} {s t : CPU} :
      UserSteps r p j s k t n → Segment r j p s k p t
  | trap {j k : Nat} {p : Fin 16} {s t : CPU} :
      At r j p s → KernelReturn r j k p (gpr s 0).toNat (gpr t 0) →
      At r k p t → Segment r j p s k p t
  | child {j k l : Nat} {p child : Fin 16} {s t : CPU} {pid : Word} :
      At r j p s → KernelReturn r j k p 22 pid → 0 < pid.toNat → pid.toNat < 2^63 →
      j < l → p ≠ child → At r l child t → gpr t 0 = 0 →
      (ramReadU32 (fsRam r l) (Roles.procAddr child +
        BitVec.ofNat 64 Kernel.Spec.KernelLinkMap.pinned.procPidOff)).toNat = pid.toNat →
      Segment r j p s l child t
  | seq {j k l : Nat} {p q u : Fin 16} {s t v : CPU} :
      Segment r j p s k q t → Segment r k q t l u v → Segment r j p s l u v

theorem Segment.last (h : Segment r j p s k p' t) : At r k p' t := by
  induction h with
  | localSteps path => exact path.last
  | trap _ _ atEnd => exact atEnd
  | child _ _ _ _ _ _ atEnd _ _ => exact atEnd
  | seq _ _ _ ih => exact ih

inductive Root (r : KernelRun) (pre : List KernelOp) :
    Request → Nat → CPU → Resources → List Nat → Prop where
  | install {j index : Nat} {s : CPU} {q : Resources} {a : Attempt} :
      At r j 1 s → q.Fresh → s.RIP = pcAt 0x1750 →
      Root r pre (.setup index a) j s q [0x182a,0x185c]
  | dispatch {mark : KernelOp} {j index : Nat} {gate s : CPU} {q : Resources}
      {a : Attempt} {f : Frame} {tool : Tool} :
      mark ∈ pre → mark.request = .start index f →
      Chosen r mark.entry mark.finish j f gate s tool → Reach wide q s →
      Root r pre (.direct index a) j s q [firstSite tool]

theorem Root.here (h : Root r pre req j s q initial) : At r j 1 s := by
  cases h with
  | install actual _ _ => exact actual
  | dispatch _ _ chosen _ => obtain ⟨_,steps⟩ := chosen.scheduled; exact steps.last

theorem Root.start (h : Root r pre req j s q initial) : ToolsEffects.Prefix wide initial q s [] := by
  cases h with
  | install actual fresh ip => exact setupPrefix (.beginAt q fresh (.inl ip)) ip
  | dispatch _ _ chosen reach => exact selectedPrefix reach _ chosen.branch.rip

def SelectedBy (r : KernelRun) (pre : List KernelOp) (req : Request) (initial : List Nat) :=
  match req with
  | .setup .. => initial = [0x182a,0x185c]
  | .direct i _ => ∃ mark : KernelOp, mark ∈ pre ∧ ∃ (f : Frame) (a : Action) (gate : CPU), mark.request = Request.start i f ∧
      At r mark.finish 1 gate ∧ Harness.Tools.prepare f = some a ∧ ValidAction f a ∧
      (∃ start, ArgsLayout start f ∧ OutputAt start gate (ToolsArgs.outputs a)) ∧
      initial = [firstSite a.tool]
  | _ => False

theorem Root.selected (h : Root r pre req j s q initial) : SelectedBy r pre req initial := by
  cases h with
  | install => rfl
  | dispatch mem command chosen _ =>
    obtain ⟨a,parse,valid,id,out,_⟩ := chosen.action
    exact ⟨_,mem,_,a,_,command,chosen.run.user.last,parse,valid,out,by rw [id]⟩

inductive BodyPath (r : KernelRun) (pre : List KernelOp) (req : Request) (initial : List Nat) :
    Nat → Fin 16 → CPU → Resources → List Nat → Prop where
  | start {j : Nat} {s : CPU} {q : Resources} :
      Root r pre req j s q initial → BodyPath r pre req initial j 1 s q []
  | cpu {j k : Nat} {p : Fin 16} {s t : CPU} {q : Resources} {xs : List Nat}
      (prior : BodyPath r pre req initial j p s q xs)
      (ins : Startup.Site Mem) (member : ins ∈ (instructions (σ := Mem) wide).map Certificate.instr)
      (ip : s.RIP = pcAt ins.start) (mapped : Mapped ToolsElf.image s) (ready : ReadyToStep s)
      (access : ins.pre s) (stack : Slots q ins.start s)
      (step : stepTo s t) (time : j < k) (arrive : At r k p t) :
      BodyPath r pre req initial k p t q (recordSite ins.start xs)
  | resume {j k i dest : Nat} {p p' : Fin 16} {s t : CPU} {q : Resources} {xs : List Nat}
      (prior : BodyPath r pre req initial j p s q xs)
      (edge : Continuation i dest) (ip : s.RIP = pcAt i) (ret : t.RIP = pcAt dest)
      (abi : ToolsEffects.Saved i s t) (fresh : (ToolsEffects.advance q i (gpr t 0)).Fresh)
      (run : Segment r j p s k p' t) :
      BodyPath r pre req initial k p' t (ToolsEffects.advance q i (gpr t 0)) (recordSite i xs)

theorem BodyPath.project (h : BodyPath r pre req initial j p s q xs) :
    At r j p s ∧ SelectedBy r pre req initial ∧ ToolsEffects.Prefix wide initial q s xs := by
  induction h with
  | start root => exact ⟨root.here,root.selected,root.start⟩
  | cpu _ ins member ip mapped ready access stack step _ arrive ih =>
    exact ⟨arrive,ih.2.1,.cpu ih.2.2 ins member ip mapped ready access stack step⟩
  | resume _ edge ip ret abi fresh run ih =>
    exact ⟨run.last,ih.2.1,.resume ih.2.2 edge ip ret abi fresh⟩

theorem BodyPath.syscall (h : BodyPath r pre req initial j p s q xs) (trap : AtSyscall s) :
    let cpu := (r.state j).cpu
    At r j p s ∧ SelectedBy r pre req initial ∧
    Permitted q cpu.GPR[0] cpu.GPR[7] cpu.GPR[6] cpu.GPR[2] cpu.GPR[10] ∧
    cpu.GPR[0] ≠ 34 ∧ cpu.GPR[0] ≠ 35 ∧
    Schedule initial (indexOfPc cpu.RIP :: xs) (following (indexOfPc cpu.RIP)) ∧
    (∀ a : Action, initial = [firstSite a.tool] → ∀ c : Workspace.Choices,
      directCalls a c = Workspace.invoke a c ∧
      ∃ k, opTrace a c.chunks (indexOfPc cpu.RIP :: xs) <+:
        (Workspace.invoke a {chunks := c.chunks, reads := k}).map Attempt.op) := by
  obtain ⟨actual,selected,path⟩ := h.project
  obtain ⟨allowed,_,tx,rx,_,_,order,cmd,_⟩ := toolsEffects_refines_workspace path trap
  dsimp only
  rw [actual.regs,actual.ip]
  exact ⟨actual,selected,allowed,tx,rx,order,cmd⟩

end JobChannel.HTTPS.Agent.ToolsShared
