import Kernel.Proofs.ProcessFilesChmodDelta
import Kernel.Proofs.ProcessFilesChmodLookup
import Kernel.Proofs.ProcessFilesDomain
import Kernel.Proofs.ProcessFilesPermissions

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode Applied PathAt AtPath mode owner)
open ProcessRun (fieldAddr field_nat field_load)
open SlotModel.FsRun.FamilyFiles (chmodUpdate scratchRecords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {i : Fin 16} {j l t : Nat} {ip : Addr}

private theorem permissionBits (old : BitVec 32) (arg : Addr) :
    ((old &&& 0xf000) ||| (arg.setWidth 32 &&& 0x1ff)).toNat % 512 = arg.toNat % 512 := by
  have eq : ((old &&& 0xf000) ||| (arg.setWidth 32 &&& 0x1ff)).setWidth 9 = arg.setWidth 9 := by
    bv_kernel
  have low := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at low
  exact low

theorem chmodMode {m r : Ram} (u : Inode) (arg : Addr)
    (keep : Frame Inputs (chmodUpdate m u.val arg) r) :
    mode r u % 512 = arg.toNat % 512 := by
  have field : inoMode (chmodUpdate m u.val arg) u.val = inoMode r u.val :=
    Fields.table (keep.mono fun _ hp => inodeInput hp) u.isLt 16 32 (by decide)
  rw [mode_read,← field]
  unfold inoMode chmodUpdate
  rw [read_back _ _ _ (by decide) (by decide)]
  exact permissionBits _ _

variable [Kernel.Proofs.NetworkConfig]

theorem chmodOwner {m : Ram} (u : Inode) (arr : Arrived w e sig b j i ip 10 l h)
    (fr : Frame FsRun.Records h.cpu.external m)
    (own : inoUid m u.val = memLoad m (fieldAddr i 700) 32) :
    let x := Checked.Execution.traceWith e sig b j
    owner x.cpu.external u = (Transport.procField ProcessView.link x i ProcessView.link.procUidOff).toNat := by
  have area : Inside FsRun.Records (fieldAddr i 700) 4 := by
    unfold Inside
    rw [field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by unfold FsRun.Records; omega⟩
  have table : Frame (Window 0x222ae0 0x206800) (Checked.Execution.traceWith e sig b j).cpu.external m := by
    refine (arr.scalar.tables.mono ?_).trans (fr.mono ?_)
    · intro _ hp
      exact .inl (.inr ⟨hp.1,by unfold Window at hp; omega⟩)
    intro _ hp
    exact FsRun.TableBytes.records (.inl (.inr ⟨hp.1,by unfold Window at hp; omega⟩))
  have uid : inoUid (Checked.Execution.traceWith e sig b j).cpu.external u.val = inoUid m u.val :=
    Fields.table table u.isLt 20 32 (by decide)
  dsimp only
  rw [owner_read,uid,own]
  exact congrArg BitVec.toNat ((fr.load (n := 32) area).trans
    ((arr.pathField (off := 700) (by decide) (by decide)).trans
      (field_load _ i (off := 700) (by decide))))

theorem ChmodAt.value
    (out : ChmodAt (ChmodLookup (Checked.Execution.traceWith e sig b j) i) w e sig b j i ip t c)
    (nr : (Checked.Execution.traceWith e sig b j).cpu.GPR[0].toNat = 10) :
    c.cpu.GPR[0].toInt < 0 ∨ ProcessView.Files.Success (Checked.Execution.traceWith e sig b j) c i := by
  obtain ⟨_,_,_,_,h,arr,_,y,z,pre,lookup,result,mt⟩ := out
  rcases result with ⟨r,neg,back⟩ | ⟨v,ok,idx,hi,own,back⟩
  · left
    change (view c).regs[0].toInt < 0
    rw [mt.regs,back.value]
    rwa [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
  right
  simp only [ProcessView.Files.Success,nr]
  have zero : c.cpu.GPR[0] = 0 := by
    change (view c).regs[0] = 0
    rw [mt.regs,back.value]
  refine ⟨congrArg BitVec.toNat zero,?_⟩
  intro path given
  let u : Inode := ⟨v,hi⟩
  refine ⟨u,lookup ok u idx.symm path given,chmodOwner u arr (scratchRecords pre.frame) own,?_⟩
  have keep : Frame Inputs (chmodUpdate y.ram u.val (view h).regs[2]) c.cpu.external := by
    rw [← show z.ram = chmodUpdate y.ram u.val (view h).regs[2] from back.ram]
    exact mt.mem
  rw [chmodMode u _ keep,arr.scalar.buf]

theorem chmodApplied (plan : ProcessPath.Plan) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b t) (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 10)
    (links : ProcessPath.Links (traceWith e sig b j).cpu.external)
    (app : Applied (traceWith e sig b) j t) :
    ProcessView.Files.Effect (traceWith e sig b) i j t := by
  by_cases cap : Transport.procField ProcessView.link (traceWith e sig b j) i
      ProcessView.link.procFsCapOff = 0
  · exact (deniedApplied hb cov call (by rw [nr]; unfold CheckedNumber; decide) cap app).2
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  have notMkdir : ProcessView.nr (traceWith e sig b) j ≠ 12 :=
    fun eq => absurd (nr.symm.trans eq) (by decide)
  rw [pre] at nr cap links
  obtain ⟨m,le,applied,ans⟩ := chmodResult ent issued nr cap (chmodLookup plan ent issued links)
    app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  refine ⟨?_,?_,fun mkdir => (notMkdir mkdir).elim⟩
  · rw [pre,sim.state cov]
    exact ans.delta ent
  rw [pre,sim.state cov]
  exact ans.value nr

theorem chmodEffect (plan : ProcessPath.Plan) (links : LinksAtCall w e sig b) :
    EffectFor w e sig b 10 := by
  intro i j t hb cov call nr _ app
  exact chmodApplied plan hb cov call nr (links hb (cov.mono app.order) call) app

theorem chmodHandler (plan : ProcessPath.Plan) (links : LinksAtCall w e sig b) :
    Chmod w e sig b :=
  ⟨chmodEffect plan links,chmodWords⟩

end Kernel.Proofs.Direct.ProcessFiles
