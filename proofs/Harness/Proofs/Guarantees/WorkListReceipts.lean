import Harness.Proofs.Guarantees.WorkListChoices
import Harness.Proofs.Guarantees.WorkListService
import Harness.Proofs.ProcessWorkspaceReceipt
import Harness.Proofs.ProcessWorkspaceSession
import Harness.Proofs.ProcessWorkOpenSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace Harness.Proofs.ProcessWorkspace.WorkList
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open JobChannel.HTTPS.Agent.ProcessResults (Past Resume)
open JobChannel.HTTPS.Agent.ToolsShared (CPU Area)
open Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open ToolIO (Accepted Arguments)
open ResultIO (FileCall)

structure Inputs (r : KernelRun) (k n : Nat) : Prop where
  kernel : JobChannel.HTTPS.Agent.Kernel
  covered : r.Covered (k+n)
  history : Files.History large r.state k (k+n)
  outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m
  kept : OpenHistory r k (k+n)
  paths : Paths r k n
  two : OpenTwo r k n

variable {r : KernelRun} {k n i j t pc : Nat} {f : JobChannel.Harness.Frame} {a : Tools.Action}
  {s u : CPU} {e first : ResultIO.Event} {prev : List ResultIO.Event}
  {op : Workspace.Op}

def openOp (a : Tools.Action) : Workspace.Op :=
  .openFile 2 (Workspace.work a.first) {} 0

noncomputable def okAt (r : KernelRun) (stop j : Nat) : Bool := by
  classical
  exact decide (∃ t ≤ stop, Files.Applied r.state j t ∧ 0 ≤ (r.state t).cpu.GPR[0].toInt)

theorem okAt_iff {stop : Nat} (bound : t ≤ stop) (app : Files.Applied r.state j t) :
    okAt r stop j = true ↔ 0 ≤ (r.state t).cpu.GPR[0].toInt := by
  classical
  unfold okAt
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨m,_,other,h⟩
    rcases Nat.lt_trichotomy m t with lt | rfl | gt
    · exact (app.first m other.order lt other.pc).elim
    · exact h
    · exact (other.first t app.order gt app.pc).elim
  · exact fun h => ⟨t,bound,app,h⟩

theorem okAt_return (d : Inputs r k n) (res : Resume r k n e s u pc)
    (args : Arguments (r.state e.issue) 1 op) :
    okAt r (k+n) e.issue = true ↔ 0 ≤ e.code r := by
  obtain ⟨t,lt,app,eq,_⟩ := d.history.returned 1 _ _ res.lo res.hi res.call
    (arguments_number args) res.next
  rw [okAt_iff (Nat.le_trans (Nat.le_of_lt lt) res.hi) app,ResultIO.Event.code,eq]
  exact Iff.rfl

private theorem reported (d : Inputs r k n) (lo : k ≤ j) (hi : j < k+n)
    (call : Call large r.state 1 j) (args : Arguments (r.state j) 1 op)
    (shape : op = openOp a ∨ op = .listDir 2 ∨ op = .close 2) :
    Reported r j (k+n) ⟨op,okAt r (k+n) j⟩ := by
  intro t before app
  constructor
  · have test := okAt_iff before app
    cases h : okAt r (k+n) j with
    | false =>
      have no : (r.state t).cpu.GPR[0].toInt < 0 := Int.lt_of_not_ge
        fun ok => Bool.false_ne_true (h.symm.trans (test.mpr ok))
      have high : 2^64 ≤ 2 * (r.state t).cpu.GPR[0].toNat := BitVec.toInt_neg_iff.mp no
      change 2^63 ≤ (r.state t).cpu.GPR[0].toNat
      omega
    | true =>
      have ok := test.mp h
      have small : 2 * (r.state t).cpu.GPR[0].toNat < 2^64 := BitVec.toInt_pos_iff.mp ok
      have low : (r.state t).cpu.GPR[0].toNat < 2^63 := by omega
      rcases shape with rfl | rfl | rfl
      · exact d.two j lo hi call (BitVec.eq_of_toNat_eq args.1) t before app ok
      · exact low
      · exact low
  · rcases shape with rfl | rfl | rfl <;> intro impossible <;> cases impossible

structure Prepared (r : KernelRun) (k n i j : Nat) (op : Workspace.Op) : Prop where
  args : Arguments (r.state j) 1 op
  receipt : Receipt r k (k+n) (j,1) (.direct i ⟨op,okAt r (k+n) j⟩)

theorem Prepared.resumed (h : Prepared r k n i e.issue op)
    (d : Inputs r k n) (res : Resume r k n e s u pc) :
    FileCall r k e op ∧ (okAt r (k+n) e.issue = true ↔ 0 ≤ e.code r) :=
  ⟨h.receipt.fileCall (e := e) d.history d.outside d.kept res.lo res.hi res.call res.next,
    okAt_return d res h.args⟩

private theorem prepareCall (d : Inputs r k n) (lo : k ≤ j) (hi : j < k+n)
    (call : Call large r.state 1 j) (acc : Accepted r k j i f a) (dir : a.tool = .listDir)
    (args : Arguments (r.state j) 1 op) (record : OpenRecord r k j 1 op)
    (shape : op = openOp a ∨ op = .listDir 2 ∨ op = .close 2) :
    Prepared r k n i j op := by
  have direct : Workspace.Direct a op := by
    simpa only [Workspace.Direct,dir,openOp] using shape
  exact ⟨args,_,rfl,⟨.inl rfl,⟨f,a,acc,direct⟩,args⟩,record,reported d lo hi call args shape⟩

theorem prepareOpen (d : Inputs r k n) (lo : k ≤ j) (hi : j < k+n)
    (call : Call large r.state 1 j) (acc : Accepted r k j i f a) (dir : a.tool = .listDir)
    (here : ProcessTools.Sample r j 1 s) (nr : gpr s 0 = 4) (path : gpr s 7 = 0x10002c0d0)
    (flags : gpr s 6 = 0) (md : gpr s 2 = 0)
    (data : Resident s.external 0x10002c0d0 (Harness.Spec.ToolsArgs.outputs a).first) :
    Prepared r k n i j (openOp a) := by
  have area : Area 0x10002c0d0 (Harness.Spec.ToolsArgs.outputs a).first.length := by
    have len := acc.2.2.1.first.2.1
    simp only [Harness.Spec.ToolsArgs.outputs,List.length_append,List.length_cons,List.length_nil]
    left
    change 0x100003000 ≤ 0x10002c0d0 ∧ 0x10002c0d0 + _ ≤ 0x100047000
    omega
  have bytes := (ProcessTools.buffer_iff (s := {s with GPR := (r.state j).cpu.GPR})
    here.project here.maps area).mp data
  have location := d.paths.first acc call hi bytes
  have x7 : (r.state j).cpu.GPR[7] = 0x10002c0d0 := (here.equal.regs.gpr 7).symm.trans path
  have x6 : (r.state j).cpu.GPR[6] = 0 := (here.equal.regs.gpr 6).symm.trans flags
  have x2 : (r.state j).cpu.GPR[2] = 0 := (here.equal.regs.gpr 2).symm.trans md
  refine prepareCall d lo hi call acc dir ?_ (by trivial) (.inl rfl)
  exact ⟨by rw [here.rax,nr]; rfl,by rw [x7]; exact location,by rw [x6]; rfl,.inl rfl,
    by rw [x2]; rfl⟩

theorem held (d : Inputs r k n) (hi : j < k+n)
    (here : ProcessTools.Sample r j 1 s) (past : Past r k j i f (first :: prev))
    (opened : FileCall r k first (openOp a)) (value : first.code r = 2)
    (prior : ∀ x ∈ prev, FileCall r k x (.listDir 2)) :
    ToolIO.WorkFd (r.state j) 1 2 ∧ OpenUse r k j 2 (Workspace.work a.first) first.issue := by
  have returned : (r.state first.resume).cpu.GPR[0].toNat = 2 := by
    have val : (r.state first.resume).cpu.GPR[0].toInt = 2 := value
    have sign := BitVec.toInt_pos_iff.mp (show 0 ≤ (r.state first.resume).cpu.GPR[0].toInt by omega)
    rw [BitVec.toInt_eq_toNat_of_lt sign] at val
    omega
  have use : OpenUse r k j 2 (Workspace.work a.first) first.issue := by
    refine open_use d.kernel (d.covered.mono (Nat.le_of_lt hi)) here.user past
      (e := first) (by simp) opened.1.1 opened.1.2.1 (by rw [value]; decide) returned ?_
    intro x hit _
    rcases List.mem_cons.mp hit with eq | mem
    · rw [eq,show first.nr r = 4 from opened.1.1]; decide
    · rw [show x.nr r = 11 from (prior x mem).1.1]; decide
  exact ⟨(recover_open d.history d.outside d.kept (Nat.le_of_lt hi) here.user use).1,use⟩

theorem prepareList (d : Inputs r k n) (hi : j < k+n)
    (call : Call large r.state 1 j) (acc : Accepted r k j i f a) (dir : a.tool = .listDir)
    (here : ProcessTools.Sample r j 1 s) (past : Past r k j i f (first :: prev))
    (opened : FileCall r k first (openOp a)) (value : first.code r = 2)
    (prior : ∀ x ∈ prev, FileCall r k x (.listDir 2)) (nr : gpr s 0 = 11)
    (fd : gpr s 7 = 2) (cap : gpr s 2 = 8192) :
    Prepared r k n i j (.listDir 2) := by
  obtain ⟨work,use⟩ := held d hi here past opened value prior
  have x7 : (r.state j).cpu.GPR[7] = 2 := (here.equal.regs.gpr 7).symm.trans fd
  have x2 : (r.state j).cpu.GPR[2] = 8192 := (here.equal.regs.gpr 2).symm.trans cap
  refine prepareCall d past.lo hi call acc dir ?_ ⟨rfl,_,_,use⟩ (.inr (.inl rfl))
  exact ⟨by rw [here.rax,nr]; rfl,by rw [x7]; rfl,work,by rw [x2]; rfl⟩

theorem prepareClose (d : Inputs r k n) (hi : j < k+n)
    (call : Call large r.state 1 j) (acc : Accepted r k j i f a) (dir : a.tool = .listDir)
    (here : ProcessTools.Sample r j 1 s) (past : Past r k j i f (first :: prev))
    (opened : FileCall r k first (openOp a)) (value : first.code r = 2)
    (prior : ∀ x ∈ prev, FileCall r k x (.listDir 2)) (nr : gpr s 0 = 5) (fd : gpr s 7 = 2) :
    Prepared r k n i j (.close 2) := by
  obtain ⟨work,use⟩ := held d hi here past opened value prior
  have x7 : (r.state j).cpu.GPR[7] = 2 := (here.equal.regs.gpr 7).symm.trans fd
  refine prepareCall d past.lo hi call acc dir ?_ ⟨rfl,_,_,use⟩ (.inr (.inr rfl))
  exact ⟨by rw [here.rax,nr]; rfl,by rw [x7]; rfl,work⟩

theorem service (d : Inputs r k n) : Service r k n where
  opening {i f a e s t} dir _ acc res nr path flags md data := by
    have hi := Nat.lt_of_lt_of_le res.next.order res.hi
    have h := prepareOpen d res.lo hi res.call acc dir res.before nr path flags md data
    refine ⟨(h.resumed d res).1,?_⟩
    intro good
    obtain ⟨m,lt,app,result,_⟩ :=
      d.history.returned 1 _ _ res.lo res.hi res.call (arguments_number h.args) res.next
    unfold ResultIO.Event.code at good ⊢
    rw [result] at good ⊢
    have fd := d.two _ res.lo hi res.call (res.before.rax.trans nr) m
      (Nat.le_trans (Nat.le_of_lt lt) res.hi) app good
    rw [BitVec.toInt_eq_toNat_of_lt (BitVec.toInt_pos_iff.mp good),fd]
    rfl
  listing dir past acc opened value prior res nr fd _ cap :=
    ((prepareList d (Nat.lt_of_lt_of_le res.next.order res.hi) res.call acc dir
      res.before past opened value prior nr fd cap).resumed d res).1
  close dir past acc opened value prior res nr fd :=
    ((prepareClose d (Nat.lt_of_lt_of_le res.next.order res.hi) res.call acc dir
      res.before past opened value prior nr fd).resumed d res).1

end Harness.Proofs.ProcessWorkspace.WorkList
