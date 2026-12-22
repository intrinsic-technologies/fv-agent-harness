import Harness.Proofs.ToolsSharedRights
import Harness.Proofs.ToolsSharedBody
import Harness.Proofs.ToolsSharedAbi

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness KernelRamfs
open _root_.JobChannel.Harness.Workspace (Inode Owner Request Attempt Op Edit)

variable {r : KernelRun} {k l j : Nat} {m m' : Ram} {s : Workspace.State}
  {x y : FsNames} {op : KernelOp} {i : Inode} {u : Slot} {e : Edit}
  {req : Request} {ops : List KernelOp} {init : Workspace.Initial}

open JobChannel.Gate (gpr)
open ToolsEffects (Resources AtSyscall)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {pre : List KernelOp} {a : Attempt}

def Witness (r : KernelRun) (pre : List KernelOp) (op : KernelOp) (a : Attempt) : Prop :=
  (∃ i pid, op.request = .child i pid a ∧
    let cpu := (r.state op.entry).cpu
    ArgsAt cpu.external op.caller cpu.GPR[7] cpu.GPR[6] cpu.GPR[2] a.op) ∨
  ∃ (initial : List Nat) (s : CPU) (q : Resources) (xs : List Nat),
    BodyPath r pre op.request initial op.entry op.caller s q xs ∧ AtSyscall s ∧
    ArgsAt (fsRam r op.entry) op.caller (gpr s 7) (gpr s 6) (gpr s 2) a.op

theorem Witness.registers (h : Witness r pre op a) :
    let cpu := (r.state op.entry).cpu
    ArgsAt cpu.external op.caller cpu.GPR[7] cpu.GPR[6] cpu.GPR[2] a.op := by
  rcases h with ⟨_,_,_,args⟩ | ⟨_,s,_,_,path,trap,args⟩
  · exact args
  · dsimp only
    rw [(path.syscall trap).1.regs]
    exact args

def PhysicalOrder (r : KernelRun) (pre : List KernelOp) (op : KernelOp) :=
  let cpu := (r.state op.entry).cpu
  ∃ q initial xs, SelectedBy r pre op.request initial ∧
    ToolsEffects.Permitted q cpu.GPR[0] cpu.GPR[7] cpu.GPR[6] cpu.GPR[2] cpu.GPR[10] ∧
    cpu.GPR[0] ≠ 34 ∧ cpu.GPR[0] ≠ 35 ∧
    ToolsEffects.Schedule initial (ToolsEffects.indexOfPc cpu.RIP :: xs)
      (ToolsEffects.following (ToolsEffects.indexOfPc cpu.RIP)) ∧
    (∀ action : Tools.Action, initial = [ToolsEffects.firstSite action.tool] →
      ∀ c : Workspace.Choices, ToolsEffects.directCalls action c = Workspace.invoke action c ∧
      ∃ k, ToolsEffects.opTrace action c.chunks (ToolsEffects.indexOfPc cpu.RIP :: xs) <+:
        (Workspace.invoke action {chunks := c.chunks, reads := k}).map Attempt.op)

theorem Witness.order (h : Witness r pre op a)
    (tools : op.request.owner = .tools) : PhysicalOrder r pre op := by
  rcases h with ⟨_,_,eq,_⟩ | ⟨initial,s,q,xs,path,trap,_⟩
  · rw [eq] at tools; contradiction
  · exact ⟨q,initial,xs,(path.syscall trap).2⟩

def Role (x : FsNames) (op : KernelOp) (act : Op) :=
  match op.request, act with
  | .direct _ _, .exec .. => op.caller.val ≥ 3
  | _, _ => x.process op.request.owner = some op.caller

def pidAt (r : KernelRun) (j : Nat) (p : Fin 16) :=
  ramReadU32 (fsRam r j) (Roles.procAddr p + BitVec.ofNat 64 Kernel.Spec.KernelLinkMap.pinned.procPidOff)

structure RoundTrip (r : KernelRun) (pre : List KernelOp) (op : KernelOp) (x : FsNames)
    (a : Attempt) (result : Low.Word) : Prop where
  source : Witness r pre op a
  routed : Routed false r op.entry op.finish op.caller (nr a.op) result
  uid : procUid (fsRam r op.entry) op.caller = UID_TOOLS
  role : Role x op a.op
  resultWord : ResultAt result.toNat a
  pid : pidAt r op.entry op.caller = pidAt r op.finish op.caller
  away : ∀ j, op.entry < j → j < op.finish →
    (r.state j).cpu.CPL ≠ 3 ∨ (r.state j).cpu.CR3 ≠ c6iMetalLayout.slotPml4 op.caller

theorem RoundTrip.kernel {result : Low.Word} (h : RoundTrip r pre op x a result) :
    KernelReturn r op.entry op.finish op.caller (nr a.op) result := h.routed.kernel

def Occurrence (r : KernelRun) (pre : List KernelOp) (op : KernelOp) (x : FsNames) :=
  match op.request.attempt with
  | some a => ∃ result, RoundTrip r pre op x a result
  | none => match op.request with
    | .start _ frame => ∃ gate, ParserSpan r op.entry op.finish frame gate
    | _ => op.entry ≤ op.finish

theorem Occurrence.trip (h : Occurrence r pre op x) (eq : op.request.attempt = some a) :
    ∃ result, RoundTrip r pre op x a result := by
  rw [Occurrence,eq] at h
  exact h

theorem Occurrence.issued (h : Occurrence r pre op x) : op.issued r x := by
  intro a eq
  obtain ⟨word,w⟩ := h.trip eq
  have call := w.kernel
  refine ⟨call.order,call.entered,w.uid,w.role,call.number,w.source.registers,
    call.returned.1,call.returned.2,?_,w.pid,?_⟩
  · rw [call.out]; exact w.resultWord
  · intro j lo hi ring
    exact (w.away j lo hi).resolve_left (fun no => no ring)

theorem Occurrence.issuer (h : Occurrence r pre op x) (cur : Current s op) : Issuer x op := by
  intro act ap
  obtain ⟨a,eq,rfl,_⟩ := cur.request ap
  obtain ⟨_,w⟩ := h.trip eq
  exact w.role

def accepted (req : Request) : Option Op :=
  req.attempt.bind fun a => if a.ok then some a.op else none

theorem Occurrence.current (h : Occurrence r pre op x) (rep : RepresentsFs m s x)
    (label : op.applied = accepted op.request) : Current s op := by
  unfold Current
  rw [label,accepted,Workspace.action]
  cases eq : op.request.attempt with
  | none => rfl
  | some a =>
    obtain ⟨_,w⟩ := h.trip eq
    have live : (op.request.owner == .tools || s.table.live op.request.owner) = true := by
      by_cases parent : op.request.owner = .tools
      · simp [parent]
      · have role := w.role
        unfold Role at role
        split at role
        · rename_i direct _ _
          simp_all only [Workspace.Request.owner,not_true_eq_false]
        · have live := (rep.table.processes _ _ role).2.resolve_left parent
          simp [live]
    simp [live]

theorem Occurrence.marker (h : Occurrence r pre op x) {idx : Nat} {frame : Frame}
    (eq : op.request = .start idx frame) :
    ∃ gate, At r op.finish 1 gate ∧ Decoded (atSlot r op.entry) gate frame ∧
      ToolsElf.ParserReturn gate frame ∧ ToolsElf.Selection gate frame := by
  rw [Occurrence,eq] at h
  obtain ⟨gate,span⟩ := h
  exact ⟨gate,span.returned⟩

end JobChannel.HTTPS.Agent.ToolsShared
