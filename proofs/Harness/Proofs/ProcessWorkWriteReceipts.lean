import Harness.Proofs.ProcessWorkWriteModel
import Harness.Proofs.ProcessWorkWriteLoop
import Harness.Proofs.ProcessWorkspaceReceipt
import Kernel.Proofs.ProcessFilesWriteRetry

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace Harness.Proofs.ProcessWorkWrite
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open Kernel.Spec.Guarantees.ProcessView (Call)
open Kernel.Spec.Guarantees.ProcessView.Files (History Applied)
open Kernel.Spec.Guarantees (Booted)
open ProcessToolFiles ProcessWorkspace
open ToolsShared (CPU Area)
open ProcessResults (Entry Resume Past)
open JobChannel.HTTPS.Agent.ProcessWorkWrite (Opening Offered Closing)
open ToolIO (Arguments Accepted WorkFd)

structure Inputs (r : KernelRun) (k n : Nat) : Prop where
  pin : Kernel.Proofs.Direct.pin = large
  kernel : JobChannel.HTTPS.Agent.Kernel
  covered : r.Covered (k+n)
  history : History large r.state k (k+n)
  outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m
  kept : OpenHistory r k (k+n)
  paths : Paths r k n
  two : OpenTwo r k n

variable {r : KernelRun} {k n i j pc o m : Nat} {s b t u : CPU}
  {f : JobChannel.Harness.Frame} {a : Tools.Action} {x : Workspace.Attempt}
  {first e : ResultIO.Event} {middle : List ResultIO.Event} {value : Int}

theorem note (acc : Accepted r k j i f a) (tool : a.tool = .writeFile)
    (args : Arguments (r.state j) 1 x.op)
    (shape : Workspace.Replacement (Workspace.work a.first) 420 a.value x.op)
    (record : OpenRecord r k j 1 x.op) (result : Reported r j (k+n) x) :
    Noted r k n i j x := by
  have direct : Workspace.Direct a x.op := by simpa only [Workspace.Direct,tool] using shape
  exact ⟨x,rfl,⟨.inl rfl,⟨f,a,acc,direct⟩,args⟩,record,result⟩

theorem Noted.event (proof : Noted r k n i e.issue x) (d : Inputs r k n)
    (res : Resume r k n e t u pc) : EventAt r k n e x := by
  have file := Receipt.fileCall (e := e) proof d.history d.outside d.kept res.lo res.hi res.call res.next
  obtain ⟨y,hit,issued,_,reported⟩ := proof
  have eq : x = y := Option.some.inj hit
  subst y
  exact ⟨res.next,res.hi,file,outcome d.history res.lo res.call issued reported⟩

theorem EventAt.answer (h : EventAt r k n e x) :
    ∃ t ≤ k+n, Applied r.state e.issue t ∧
      (r.state e.resume).cpu.GPR[0] = (r.state t).cpu.GPR[0] := by
  obtain ⟨_,_,t,lt,app,eq,_⟩ := h.file
  exact ⟨t,Nat.le_trans (Nat.le_of_lt lt) h.bound,app,eq.symm⟩

theorem Inputs.noRetry (d : Inputs r k n) (event : EventAt r k n e x)
    (res : Resume r k n e t u 0x1072) (nr : gpr t 0 = 1) :
    gpr u 0 ≠ 0xfffffffffffffff5 := by
  obtain ⟨l,hi,app,eq⟩ := event.answer
  have hb : Booted Kernel.Proofs.Direct.pin r.world r.env r.initial := by rw [d.pin]; exact r.boot
  have call : Call Kernel.Proofs.Direct.pin r.state 1 e.issue := by rw [d.pin]; exact res.call
  have one : (r.state e.issue).cpu.GPR[0].toNat = 1 := by rw [res.before.rax,nr]; rfl
  have ne := Kernel.Proofs.Direct.ProcessFiles.writeNoRetry hb (d.covered.mono hi) call one app
  have same : gpr u 0 = (r.state e.resume).cpu.GPR[0] := BitVec.toInt_inj.mp res.result
  rw [same,eq]
  exact ne

theorem Inputs.openArgs (d : Inputs r k n) (hi : j < k+n) (call : Call large r.state 1 j)
    (acc : Accepted r k j i f a) (here : ProcessTools.Sample r j 1 t)
    (entry : Entry s f a) (op : Opening s t a) :
    Arguments (r.state j) 1 (opening a true).op := by
  have area : Area 0x10002c0d0 (Harness.Spec.ToolsArgs.outputs a).first.length := by
    have len := (Tools.prepare_safe entry.prepared).first.2.1
    simp only [Harness.Spec.ToolsArgs.outputs,List.length_append,List.length_cons,List.length_nil]
    left
    change 0x100003000 ≤ 0x10002c0d0 ∧ 0x10002c0d0 + _ ≤ 0x100047000
    omega
  have bytes := (ProcessTools.buffer_iff (s := {t with GPR := (r.state j).cpu.GPR})
    here.project here.maps area).mp (op.toKept.path entry)
  have location := d.paths.first acc call hi bytes
  have name : (r.state j).cpu.GPR[7] = 0x10002c0d0 := (here.equal.regs.gpr 7).symm.trans op.name
  have flags : (r.state j).cpu.GPR[6] = 0x241 := (here.equal.regs.gpr 6).symm.trans op.flags
  have mode : (r.state j).cpu.GPR[2] = 420 := (here.equal.regs.gpr 2).symm.trans op.mode
  exact ⟨by rw [here.rax,op.nr]; rfl,by rw [name]; exact location,by rw [flags]; decide,
    .inr rfl,by rw [mode]; rfl⟩

structure Held (r : KernelRun) (k n : Nat) (a : Tools.Action) (first : ResultIO.Event)
    (middle : List ResultIO.Event) : Prop where
  opened : EventAt r k n first (opening a true)
  fd : (r.state first.resume).cpu.GPR[0] = 2
  writes : ∀ e ∈ middle, e.nr r = 1

theorem Held.code (h : Held r k n a first middle) : first.code r = 2 := by
  rw [ResultIO.Event.code,h.fd]; rfl

theorem Held.push (h : Held r k n a first middle) (nr : e.nr r = 1) :
    Held r k n a first (middle ++ [e]) := by
  refine ⟨h.opened,h.fd,?_⟩
  intro x hit
  rcases List.mem_append.mp hit with prev|last
  · exact h.writes x prev
  · rw [List.mem_singleton.mp last]; exact nr

theorem Held.use (h : Held r k n a first middle) (d : Inputs r k n) (hi : j < k+n)
    (here : ProcessTools.Sample r j 1 t) (past : Past r k j i f (first :: middle)) :
    WorkFd (r.state j) 1 2 ∧ OpenUse r k j 2 (Workspace.work a.first) first.issue := by
  have nr : first.nr r = 4 := h.opened.file.1.1
  have used : OpenUse r k j 2 (Workspace.work a.first) first.issue := by
    refine open_use d.kernel (d.covered.mono (Nat.le_of_lt hi)) here.user past
      (e := first) List.mem_cons_self nr h.opened.file.1.2.1
      (by rw [h.code]; decide) (by rw [h.fd]; rfl) ?_
    intro x hit _
    rcases List.mem_cons.mp hit with eq|prev
    · rw [eq,nr]; decide
    · rw [h.writes x prev]; decide
  exact ⟨(recover_open d.history d.outside d.kept (Nat.le_of_lt hi) here.user used).1,used⟩

theorem writeArgs (here : ProcessTools.Sample r j 1 t) (op : Offered b t a o)
    (work : WorkFd (r.state j) 1 2) (amount : Nat) :
    Arguments (r.state j) 1 (.write 2 (a.value.drop o) amount) := by
  have desc : (r.state j).cpu.GPR[7] = 2 := (here.equal.regs.gpr 7).symm.trans op.desc
  have data : (r.state j).cpu.GPR[6] = gpr t 6 := (here.equal.regs.gpr 6).symm
  have size : (r.state j).cpu.GPR[2] = gpr t 2 := (here.equal.regs.gpr 2).symm
  have bytes := (ProcessTools.buffer_iff (s := {t with GPR := (r.state j).cpu.GPR})
    here.project here.maps op.area).mp op.data
  exact ⟨by rw [here.rax,op.nr]; rfl,by rw [desc]; rfl,work,by rw [size]; exact op.size,
    by rw [data]; exact bytes⟩

theorem closeArgs (here : ProcessTools.Sample r j 1 t) (op : Closing s t value)
    (work : WorkFd (r.state j) 1 2) : Arguments (r.state j) 1 (.close 2) := by
  have desc : (r.state j).cpu.GPR[7] = 2 := (here.equal.regs.gpr 7).symm.trans op.fd
  exact ⟨by rw [here.rax,op.nr]; rfl,by rw [desc]; rfl,work⟩

theorem writeShape (a : Tools.Action) (o m : Nat) (le : m ≤ count (a.value.drop o)) :
    Workspace.Replacement (Workspace.work a.first) 420 a.value (chunk (a.value.drop o) m).op :=
  .inr (.inl ⟨a.value.drop o,m,rfl,⟨a.value.take o,List.take_append_drop o a.value⟩,le⟩)

end Harness.Proofs.ProcessWorkWrite
