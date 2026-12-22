import Kernel.Proofs.ProcessFileRegularLiveResolve
import Kernel.Proofs.ProcessFileRegularCountCreate
import Kernel.Proofs.ProcessFilesOpenEffectSuccess
import Kernel.Proofs.ProcessFilesRows

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.Open
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Inode Description Applied File)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private theorem descriptorNat (d : Fin 32) : (BitVec.ofNat 64 d.val).toNat = d.val := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem publishedInode {c : PlatformState} {p : Fin 16} {d f : Fin 32}
    {o a : Description} {u v : Inode}
    (ax : c.cpu.GPR[0] = BitVec.ofNat 64 d.val) (file : File c p d.val o u)
    (ret : c.cpu.GPR[0] = BitVec.ofNat 64 f.val) (installed : File c p f.val a v) :
    u.val = v.val := by
  have index := congrArg BitVec.toNat (ax.symm.trans ret)
  rw [descriptorNat,descriptorNat] at index
  obtain ⟨i,di,si⟩ := slot_at file
  obtain ⟨j,fj,sj⟩ := slot_at installed
  have same : i = j := Fin.ext (di.trans (index.trans fj.symm))
  rw [same] at si
  have row : o = a := Fin.ext (Nat.add_right_cancel (si.symm.trans sj))
  have obj := object_at file
  rw [row] at obj
  exact obj.symm.trans (object_at installed)

theorem publishedLive [Kernel.Proofs.NetworkConfig] {w e sig b j p n ip t} (plan : LivePlan)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (parents : Parents (traceWith e sig b j).cpu.external)
    (old : both (traceWith e sig b j).cpu.external)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (app : Applied (traceWith e sig b) j t)
    (d : Fin 32) (o : Description) (u : Inode)
    (ax : (traceWith e sig b t).cpu.GPR[0] = BitVec.ofNat 64 d.val)
    (file : File (traceWith e sig b t) p d.val o u) :
    inoId (traceWith e sig b t).cpu.external u.val ≠ 0 := by
  have ok : (traceWith e sig b t).cpu.GPR[0].toInt ≥ 0 := by
    rw [ax]
    change (BitVec.ofNat 64 d.val).toInt ≥ 0
    rw [BitVec.toInt_eq_toNat_cond,descriptorNat]
    split <;> omega
  by_cases cap : ProcessRun.field (traceWith e sig b j) p ProcessRun.lm.procFsCapOff = 0
  · obtain ⟨r,_,seen,denial⟩ := denialResult call
      (by rw [nr]; unfold CheckedNumber; decide) cap app.order (.inr app.pc)
    have eq := unique seen app
    subst r
    rw [denial.result.2.2] at ok
    exact absurd ok (by decide)
  obtain ⟨_,_,arr,_,z,v,res,selected,ret,vm⟩ := selectedLive plan ent call nr cap parents old app
  rcases ret with err | ⟨y,x,i,f,hs,access,hi,cause,out⟩
  · have neg := err.value
    change (view (traceWith e sig b t)).regs[0].toInt ≥ 0 at ok
    rw [vm.regs] at ok
    rw [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
    exact absurd neg (Int.not_lt.mpr ok)
  have found : Mode.choice x ≠ none := by
    intro no
    change (view (traceWith e sig b t)).regs[0].toInt ≥ 0 at ok
    rw [vm.regs,out.result.ax,Mode.value,no] at ok
    change (-24 : Addr).toInt ≥ 0 at ok
    exact absurd ok (by decide)
  cases out with
  | full no _ _ | undo no _ _ => exact (found no).elim
  | ok _ success =>
    obtain ⟨value,a,_,held,_⟩ := published hi success vm
    have index : u.val = i := publishedInode ax file value held
    have kept := (OpenResult.installed hi success vm).2.1.id
    have src := OpenResult.origin arr (domainAtIssued ent call).next res hs access
    rw [index,← kept]
    rcases cause with ⟨idx,present⟩ | ⟨_,made⟩
    · rw [present.tail.ram,← (src.before i hi).id]
      apply selected hs.ok ⟨i,hi⟩
      rw [src.ino,idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have init := OpenResult.allocated hs made
    exact fun zero => src.next (init.id.symm.trans zero)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
