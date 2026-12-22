import Kernel.Proofs.ChildCreateRetry
import Kernel.Proofs.ChildCreatePeerWait
import Kernel.Proofs.ProcessFilesReadValue
import Kernel.Proofs.VisitRandomCallAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open RunGuardCold.Fresh (Replied FreshKeep)
open ProcessSwitch (Approach approachAnswer byUser)
open ChildRow (Body word)
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {j k t n num l : Nat} {i q : Fin 16} {ip : Addr}

theorem Exclusive.ioStart (old : Exclusive (traceWith e sig b j) q)
    (arr : ProcessFiles.Arrived w e sig b j i ip num k a) : Exclusive a q :=
  old.tables (arr.records.mono fun _ hp => .inl hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Exclusive.ioBody (old : Exclusive a q) (fr : Frame (Body q) a.cpu.external y.cpu.external) :
    field y.cpu.external q 16 = 0 ∧ field y.cpu.external q 12 = 0 := by
  have cn := Pipe.count_nat q
  have hd := Pipe.head_nat q
  have count : Pipe.count y.cpu.external q = Pipe.count a.cpu.external q := by
    refine fr.load (a := Pipe.countAddr q) (n := 32) ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold Body Window
    omega
  have head : Pipe.head y.cpu.external q = Pipe.head a.cpu.external q := by
    refine fr.load (a := Pipe.headAddr q) (n := 32) ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold Body Window
    omega
  constructor
  · exact (ChildRow.countEq (fun _ => y) q 0).trans
      ((congrArg BitVec.toNat count).trans ((ChildRow.countEq (fun _ => a) q 0).symm.trans old.count))
  exact (ChildRow.headEq (fun _ => y) q 0).trans
    ((congrArg BitVec.toNat head).trans ((ChildRow.headEq (fun _ => a) q 0).symm.trans old.head))

theorem Exclusive.ioRows (old : Exclusive a q) (actual : traceWith e sig b k = a)
    (cov : CoveredPrefix e sig b k) (le : k ≤ t)
    (steps : Span e sig (ChildRow.LocalRowEdge w e sig k a) k a t y)
    (no : ∀ r, k ≤ r → r < t →
      ¬ word (traceWith e sig b) q r 16 < word (traceWith e sig b) q (r+1) 16) :
    field y.cpu.external q 16 = 0 ∧ field y.cpu.external q 12 = 0 := by
  have count : word (traceWith e sig b) q k 16 = 0 := by
    unfold word
    rw [actual]
    exact old.count
  have head : word (traceWith e sig b) q k 12 = 0 := by
    unfold word
    rw [actual]
    exact old.head
  obtain ⟨_,last,path⟩ := steps.traced actual cov
  have result := emptyBetween le count head (by
    intro r lo hi
    rcases path r lo hi b actual cov rfl rfl q with quiet | ⟨_,act⟩
    · exact .inl quiet
    exact .inr ⟨trivial,act.imp_right fun z => z.imp_right fun read => ⟨w,read⟩⟩) no
  unfold word at result
  rw [last] at result
  exact result

theorem Exclusive.ioReply (old : Exclusive (traceWith e sig b j) q)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (small : (regRax (traceWith e sig b j).cpu).toNat < 4) (other : i ≠ 1)
    (rp : Replied w e sig b j i ip t x)
    (actual : traceWith e sig b t = x) (long : j+1 < t) (hi : t ≤ l)
    (cov : CoveredPrefix e sig b l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1)
    (empty : field x.cpu.external q 16 = 0 ∧ field x.cpu.external q 12 = 0) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
  obtain ⟨_,_,_,src,_,_,keep,_,_,same,_,_⟩ := rp.route
  have pre := FsRun.TableBytes.channels
    (src.frame.mono (Q := FsRun.TableBytes) fun _ hp => hp.records.input)
  have channels := pre.trans same
  have reader := (binding_iff (x := traceWith e sig b j) (y := x) channels 1 2 q false).mpr old.reader
  have held : Exclusive x q :=
    ⟨readerLive rp.tables reader,empty.2,empty.1,reader,
      (binding_iff channels 1 3 q true).mpr old.writer,
      fun p fd wr h => old.only p fd wr ((binding_iff channels p fd q wr).mp h)⟩
  have frame : Frame (FreshKeep i) (traceWith e sig b j).cpu.external x.cpu.external :=
    (src.frame.mono fun _ h => h.1).trans keep
  have state := (workerGuard (FreshKeep.guards frame)).trans run
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  by_cases block : x.cpu.GPR[0] = kBlock
  · have eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu) := by
      simp only [Assembly.Slice.RetryNumber,List.mem_cons,List.not_mem_nil,or_false]
      rcases show (regRax (traceWith e sig b j).cpu).toNat = 0 ∨
          (regRax (traceWith e sig b j).cpu).toNat = 1 ∨
          (regRax (traceWith e sig b j).cpu).toNat = 2 ∨
          (regRax (traceWith e sig b j).cpu).toNat = 3 from by omega with h | h | h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
      · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
      exact .inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))
    have ready := rp.blocked ent.here ent.src chk call (cost := 1) (by decide) long eligible block
    exact blockedPeer ready other (by omega) hi user state held
  have plan := SlotModel.RandomRow.Replied.answerFramed (cost := 1) call.env ent.here ent.src chk
    call rp long block
  obtain ⟨m,d,lo,ml,path,_,pick,res,fr⟩ :=
    byUser plan (fun s => (s.guarded ent.here.boot.1).priv) actual (cov.mono hi) hi user
  have files : Frame Registry.fileBytes x.cpu.external d.cpu.external :=
    path.fold (fun _ z => Frame Registry.fileBytes x.cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ prev _ hit => prev.trans hit.1.1.1.files
  exact ⟨m,d,by omega,ml,approachAnswer (pick.ready (by decide) res),
    (workerGuard (FreshKeep.guards fr)).trans run,(PreservedTables.files (x := x) (y := d) files).2 q held⟩

end Kernel.Proofs.Direct.ChildCreate
