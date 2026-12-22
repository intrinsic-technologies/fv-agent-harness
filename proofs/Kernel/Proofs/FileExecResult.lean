import Kernel.Proofs.FileExecReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

def Earlier (s : TraceStates) (j t : Nat) : Prop :=
  ∀ u, j < u → u < t → (s u).cpu.CPL = 0 ∧ (s u).cpu.RIP ≠ 0x200cae

theorem before (resolve : ProcessPath.Plan) (validate : Validate)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 23) (lt : j < l)
    (seen : (traceWith e sig b l).cpu.CPL = 3 ∨ (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ m, j < m ∧ m ≤ l ∧ Earlier (traceWith e sig b) j m ∧
      (ReplyAt True w e sig b j i ip m (traceWith e sig b m) ∨
        AcceptedAt True w e sig b j i ip m (traceWith e sig b m)) := by
  have plan := endPlan (historyResolver resolve) validate entry call nr
  have bound {m : Nat} {c : PlatformState}
      (path : Span e sig (CheckFor True (Body w e sig i)) (j+1) (traceWith e sig b (j+1)) m c) :
      m ≤ l ∧ Earlier (traceWith e sig b) j m := by
    have p := progress entry (path.map fun _ _ _ _ _ hit => hit.1)
    have ticks := (p.physical.traced rfl call.covered).2.2
    have marked := (path.traced rfl call.covered).2.2
    have prior : Earlier (traceWith e sig b) j m := fun u lo hi =>
      ⟨(ticks u lo hi).priv,(marked u lo hi).2.1 trivial⟩
    refine ⟨Nat.le_of_not_gt ?_,prior⟩
    intro gt
    obtain ⟨priv,miss⟩ := prior l lt gt
    rcases seen with user | hit
    · exact absurd (priv.symm.trans user) (by decide)
    exact miss hit
  rcases plan (l+1) (by omega) with ⟨m,c,path,_,out⟩ | ⟨c,path⟩
  · have order := path.fold (fun k _ => j < k) (by omega)
      (fun _ _ _ _ h _ _ => Nat.lt_succ_of_lt h)
    have eq := (path.traced rfl call.covered).2.1
    subst c
    exact ⟨m,order,(bound path).1,(bound path).2,out⟩
  exact (Nat.not_succ_le_self _ (bound path).1).elim

theorem execRow {P : Ram → Prop} (resolve : ProcessPath.Plan) (validate : Validate)
    (safe : ProcessFilePool.SafeReply) (reply : Regular.AtResult P Unmodified)
    (accept : Regular.AtResult P CommitStop) (answer : Regular.AfterAnswer P)
    (commit : AfterCommit P) : Regular.CallRow P (fun nr => nr = 23) := by
  intro w e sig b j i n ip l entry call nr cov next old
  obtain ⟨t,lo,hi,_,failed|⟨stop,_⟩⟩ :=
    before resolve validate entry call nr next.order (.inl next.user)
  · obtain ⟨m,d,bound,long,_,ready,_,kept⟩ :=
      savedBeforeUser safe entry call failed (cov.mono hi) hi next.user
    exact answer entry ready cov next (by omega) bound (reply entry call kept old)
  exact commit entry call nr lo stop cov next hi (accept entry call stop old)

def Committed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (t l : Nat) : Prop :=
  let s := traceWith e sig b
  (s t).cpu.GPR[0] = 0 ∧ Survive (s j).cpu.external (s t).cpu.external ∧
    Frame c6iMetalLayout.ramfsPool.contains (s j).cpu.external (s t).cpu.external ∧
    (ProcessPath.Links (s j).cpu.external → Authorized (s j) i) ∧
    ((s l).cpu.CPL = 3 → ∃ r x, t < r ∧ r ≤ l ∧ s r = x ∧
      ((Assembly.Slice.ExecFreshReady w e sig b i r x ∧
        Frame (UserState.Reads i) (s t).cpu.external x.cpu.external) ∨
        ¬ Transport.live Direct.ProcessRun.lm x i))

omit [Kernel.Proofs.NetworkConfig] in
theorem surviveReads {m r : Ram} (fr : Frame SlotModel.SysSeek.ReadByte m r) : Survive m r := by
  apply Survive.of_agree
  exact KernelObjects.Ramfs.MetaAgree.of_agreeOn
    (FsRun.metadata_agreement (fr.mono fun _ hp => .inl (.inl hp)))
    (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])

theorem applied (resolve : ProcessPath.Plan) (validate : Validate) (commit : Commit)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 23)
    (cov : CoveredPrefix e sig b l) (lt : j < l)
    (seen : (traceWith e sig b l).cpu.CPL = 3 ∨ (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      (ReplyAt True w e sig b j i ip t (traceWith e sig b t) ∨ Committed w e sig b j i t l) := by
  obtain ⟨m,lo,hi,prior,refused|⟨⟨input,advance,slot,inode,words,fr,pool⟩,auth⟩⟩ :=
    before resolve validate entry call nr lt seen
  · obtain ⟨priv,pc,_⟩ := refused.result
    refine ⟨m,hi,⟨lo,?_,pc,fun u a c => (prior u a c).2⟩,.inl refused⟩
    intro u a c
    rcases Nat.lt_or_eq_of_le c with h | rfl
    · exact (prior u a h).1
    exact priv
  obtain ⟨t,mt,tl,steps,priv,pc,zero,kept,rest,tail⟩ :=
    commit entry call nr lo input advance slot inode words cov hi seen
  have all : Earlier (traceWith e sig b) j t := by
    intro u a c
    rcases Nat.lt_or_ge u m with less | more
    · exact prior u a less
    exact steps u more c
  refine ⟨t,tl,⟨by omega,?_,pc,fun u a c => (all u a c).2⟩,
    .inr ⟨zero,(surviveReads fr).trans kept,pool.trans rest,auth trivial,tail⟩⟩
  intro u a c
  rcases Nat.lt_or_eq_of_le c with h | rfl
  · exact (all u a h).1
  exact priv

end Kernel.Proofs.Direct.ProcessFiles.Exec
