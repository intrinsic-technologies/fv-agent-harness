import Harness.Proofs.WorkRead.ServiceSpec
import Harness.Proofs.ProcessWorkOpenSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open Kernel.Spec.Guarantees.ProcessView.Files (Applied)
open Workspace (Op)

variable {r : KernelRun} {k n i j : Nat} {f : Frame} {a : Tools.Action} {s : CPU}

private theorem unique {u v : Nat} (x : Applied r.state j u) (y : Applied r.state j v) :
    u = v := by
  rcases Nat.lt_trichotomy u v with h | h | h
  · exact (y.first u x.order h x.pc).elim
  · exact h
  · exact (x.first v y.order h y.pc).elim

private theorem sign (x : BitVec 64) : 0 ≤ x.toInt ↔ x.toNat < 2^63 := by
  have b := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem answerAtCall {op : Op} (h : Issue r k n i j f a s)
    (files : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (shape : op = .openFile 2 (Workspace.work a.first) {} 0 ∨
      op = .read 2 8192 ∨ op = .close 2)
    (args : ToolIO.Arguments (r.state j) 1 op)
    (record : OpenRecord r k j 1 op)
    (origin : ToolIO.DescriptorOrigin r k j 1 op)
    (fd : ∀ t ≤ k+n, Applied r.state j t → (r.state t).cpu.GPR[0].toInt ≥ 0 →
      ∀ path, op = .openFile 2 path {} 0 → (r.state t).cpu.GPR[0].toNat = 2) :
    ∃ ok, Answer r k n i j op ok := by
  classical
  let ok := decide (∃ t ≤ k+n, Applied r.state j t ∧ 0 ≤ (r.state t).cpu.GPR[0].toInt)
  have signAt : ∀ t ≤ k+n, Applied r.state j t →
      (ok = true ↔ 0 ≤ (r.state t).cpu.GPR[0].toInt) := by
    intro t hi first
    unfold ok
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨u,_,other,hpos⟩
      rw [unique first other]
      exact hpos
    · exact fun pos => ⟨t,hi,first,pos⟩
  have issued : ToolIO.Issued r k j 1 (.direct i ⟨op,ok⟩) :=
    ⟨.inl rfl,⟨f,a,h.accepted,by rw [Workspace.Direct,h.tool]; exact shape⟩,args⟩
  have noExec : ∀ q : Workspace.Attempt, q.op = op → ¬ (q.op matches .exec ..) := by
    intro q eq
    rw [eq]
    rcases shape with rfl | rfl | rfl <;> simp
  specialize noExec ⟨op,ok⟩ rfl
  have report : Reported r j (k+n) ⟨op,ok⟩ := by
    intro t hi first
    refine ⟨?_, fun exec => (noExec exec).elim⟩
    change KernelRamfs.ResultAt _ ⟨op,ok⟩
    simp only [KernelRamfs.ResultAt]
    by_cases good : ok = true
    · rw [ite_eq_left good]
      have nonneg := (signAt t hi first).mp good
      rcases shape with rfl | rfl | rfl
      · exact fd t hi first nonneg _ rfl
      · exact (sign _).mp nonneg
      · exact (sign _).mp nonneg
    · rw [ite_eq_right good]
      exact Nat.le_of_not_lt fun lt => good ((signAt t hi first).mpr ((sign _).mpr lt))
  refine ⟨ok,⟨⟨op,ok⟩,rfl,issued,record,report⟩,?_⟩
  intro l hi next
  have out := outcome files h.lo h.call issued report
  have file := Harness.Proofs.ProcessResults.file_call (e := ⟨j,l⟩) (a := ⟨op,ok⟩)
    args origin next hi out noExec
  obtain ⟨t,lt,first,ret⟩ := out.2 l hi next
  have eq := ret.resolve_left (fun exec => noExec exec.1)
  change (r.state l).cpu.GPR[0] = (r.state t).cpu.GPR[0] at eq
  have stop := Nat.le_trans (Nat.le_of_lt lt) hi
  refine ⟨file,by rw [eq]; exact signAt t stop first,?_⟩
  intro path which yes
  rw [eq]
  exact BitVec.eq_of_toNat_eq (fd t stop first ((signAt t stop first).mp yes) path which)

theorem readArgs (h : Issue r k n i j f a s) (nr : gpr s 0 = 0)
    (fd : gpr s 7 = 2) (len : gpr s 2 = 8192)
    (work : ToolIO.WorkFd (r.state j) 1 2) :
    ToolIO.Arguments (r.state j) 1 (.read 2 8192) := by
  have di : (r.state j).cpu.GPR[7] = 2 := (h.sample.equal.regs.gpr 7).symm.trans fd
  have dx : (r.state j).cpu.GPR[2] = 8192 := (h.sample.equal.regs.gpr 2).symm.trans len
  refine ⟨?_,?_,work,?_⟩
  · rw [h.sample.rax,nr]; rfl
  · rw [di]; rfl
  · rw [dx]; rfl

theorem closeArgs (h : Issue r k n i j f a s) (nr : gpr s 0 = 5)
    (fd : gpr s 7 = 2) (work : ToolIO.WorkFd (r.state j) 1 2) :
    ToolIO.Arguments (r.state j) 1 (.close 2) := by
  have di : (r.state j).cpu.GPR[7] = 2 := (h.sample.equal.regs.gpr 7).symm.trans fd
  exact ⟨by rw [h.sample.rax,nr]; rfl,by rw [di]; rfl,work⟩

theorem firstBuffer (h : Issue r k n i j f a s)
    (input : Resident s.external 0x10002c0d0 (Harness.Spec.ToolsArgs.outputs a).first) :
    Kernel.Spec.Guarantees.ProcessView.BytesAt (r.state j) 1 ToolIO.firstPathBuffer
      (Harness.Spec.ToolsArgs.outputs a).first := by
  have decoded := (ToolsArgs.toolArgs_model_matches_prepare f).trans h.accepted.2.1
  obtain ⟨_,eq,bound,_⟩ := (ToolsArgs.toolArgs_model_work_confined decoded).1.layout
  have len : (ToolsArgs.outputs a).first.length ≤ 256 := by
    rw [eq,List.length_append]; simp only [List.length_cons,List.length_nil]; omega
  apply (ProcessTools.buffer_iff (s := {s with GPR := (r.state j).cpu.GPR})
    h.sample.project h.sample.maps (a := 0x10002c0d0)
    (bs := (ToolsArgs.outputs a).first) ?_).mp input
  left
  change 0x100003000 ≤ 0x10002c0d0 ∧ 0x10002c0d0 + _ ≤ 0x100047000
  omega

theorem readWork (h : Issue r k n i j f a s)
    (files : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (record : OpenRecord r k j 1 (.read 2 8192)) :
    ToolIO.WorkFd (r.state j) 1 2 := by
  obtain ⟨_,_,_,_,_,_,_,_,use⟩ := record
  exact (recover_open files outside kept (Nat.le_of_lt h.hi) h.sample.user use).1

theorem closeWork (h : Issue r k n i j f a s)
    (files : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (record : OpenRecord r k j 1 (.close 2)) :
    ToolIO.WorkFd (r.state j) 1 2 := by
  obtain ⟨_,_,_,use⟩ := record
  exact (recover_open files outside kept (Nat.le_of_lt h.hi) h.sample.user use).1

theorem service (files : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (two : OpenTwo r k n)
    (first : ∀ {i f a j}, ToolIO.Accepted r k j i f a → Call large r.state 1 j → j < k+n →
      Kernel.Spec.Guarantees.ProcessView.BytesAt (r.state j) 1 ToolIO.firstPathBuffer
        (Harness.Spec.ToolsArgs.outputs a).first →
      ToolIO.WorkPath (r.state j) 1 ToolIO.firstPathBuffer (Workspace.work a.first)) :
    Service r k n := by
  constructor
  · intro i j f a s h nr path flags mode input
    have ax := h.sample.rax.trans nr
    have di : (r.state j).cpu.GPR[7] = 0x10002c0d0 := (h.sample.equal.regs.gpr 7).symm.trans path
    have si : (r.state j).cpu.GPR[6] = 0 := (h.sample.equal.regs.gpr 6).symm.trans flags
    have dx : (r.state j).cpu.GPR[2] = 0 := (h.sample.equal.regs.gpr 2).symm.trans mode
    refine answerAtCall h files (.inl rfl) ?_ True.intro True.intro ?_
    · refine ⟨?_,?_,?_,.inl rfl,?_⟩
      · rw [ax]; rfl
      · rw [di]
        exact first h.accepted h.call h.hi (firstBuffer h input)
      · rw [si]; rfl
      · rw [dx]; rfl
    · intro t hi applied pos _ _
      exact two j h.lo h.hi h.call ax t hi applied pos
  · intro i j f a s h nr fd len record
    exact answerAtCall h files (.inr (.inl rfl))
      (readArgs h nr fd len (readWork h files outside kept record)) record
      (descriptor_origin files outside kept (Nat.le_of_lt h.hi) h.sample.user record)
      (by intros; contradiction)
  · intro i j f a s h nr fd record
    exact answerAtCall h files (.inr (.inr rfl))
      (closeArgs h nr fd (closeWork h files outside kept record)) record
      (descriptor_origin files outside kept (Nat.le_of_lt h.hi) h.sample.user record)
      (by intros; contradiction)

end JobChannel.HTTPS.Agent.WorkRead
