import Kernel.Proofs.ProcessFileRegularCountAllocate
import Kernel.Proofs.ProcessFileRegularCountInstall
import Kernel.Proofs.ProcessFileRegularCountResolve
import Kernel.Proofs.ProcessFileRegularCountCwd
import Kernel.Proofs.ProcessFileRegularCountCalls
import Kernel.Proofs.ProcessFileRegularCountChoice
import Kernel.Proofs.ProcessFileRegularCountReject
import Kernel.Proofs.ProcessFilesOpenEffectOrigin

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.SysOpen (splitStores)
open SlotModel.FsRun.FamilyFiles (Scratch)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Inode Description Applied PathAt AtPath File offset)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem freeIndex {w : InitialWorld} {m : Ram} {i : Nat}
    (rt : FsRun.RuntimeTables w m) (pos : 1 ≤ i) (zero : inoId m i = 0) : 4 ≤ i := by
  apply Classical.byContradiction
  intro low
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with eq | eq | eq
  · rw [eq,rt.boot.key.dir_id] at zero
    contradiction
  · rw [eq,rt.boot.key.key_id] at zero
    contradiction
  rw [eq,rt.dir.id] at zero
  contradiction

private theorem nonzeroMode {md owner uid want : BitVec 32}
    (allowed : PermOk md owner uid want) (needed : want ≠ 0) : md ≠ 0 := by
  intro zero
  rw [zero] at allowed
  apply needed
  unfold PermOk at allowed
  have clear : permBits 0 owner uid = 0 := by unfold permBits; split <;> decide
  rw [clear] at allowed
  simpa using allowed.symm

theorem occupiedOrUnrooted [Kernel.Proofs.NetworkConfig] : AtUser Occupied ∨
    ∃ w e sig b j p n ip l t,
      PhysicalEntry LiveQueueVisits w e sig b j p ∧ IssuedCall w e sig b j p n ip ∧
      (regRax (traceWith e sig b j).cpu).toNat = 4 ∧
      CoveredPrefix e sig b l ∧ NextUser (traceWith e sig b) j l ∧
      t ≤ l ∧ Applied (traceWith e sig b) j t ∧
      (¬ ∃ path, PathAt (traceWith e sig b j) p (traceWith e sig b j).cpu.GPR[7].toNat path) ∧
      both (traceWith e sig b j).cpu.external ∧
      ∃ cwd : Inode, 4 ≤ cwd.val ∧
        (SlotModel.ProcessRun.cwd (traceWith e sig b j).cpu.external p).toNat = cwd.val ∧
        (¬ ∃ path, AtPath (traceWith e sig b j).cpu.external path cwd) ∧
        inoId (traceWith e sig b j).cpu.external cwd.val ≠ 0 ∧
        0 < count (traceWith e sig b j).cpu.external cwd ∧
        0 < (inoRefs (traceWith e sig b j).cpu.external cwd.val).toNat ∧
      ∃ (u : Inode) (o : Description) (d : Fin 32), 4 ≤ u.val ∧
        u ≠ cwd ∧
        count (traceWith e sig b j).cpu.external u = 0 ∧
        inoId (traceWith e sig b j).cpu.external u.val = 0 ∧
        inoMode (traceWith e sig b j).cpu.external u.val ≠ 0 ∧
        inoMode (traceWith e sig b j).cpu.external u.val &&& 0xf000 = 0 ∧
        (traceWith e sig b t).cpu.GPR[0] = BitVec.ofNat 64 d.val ∧
        File (traceWith e sig b t) p d.val o u ∧ offset (traceWith e sig b t).cpu.external o = 0 ∧
        inoId (traceWith e sig b t).cpu.external u.val = 0 ∧
        ∃ z : View, memLoad z.ram 0x629400 8 = 0 ∧
          memLoad z.ram 0x123fee4 32 = BitVec.ofNat 32 u.val ∧
          ∃ r h, Arrived w e sig b j p ip 4 r h ∧
            SlotModel.FsRun.SysOpen.OpenResolved (view h).regs (view h).ram z := by
  apply Classical.byContradiction
  intro neither
  apply neither
  left
  apply occupiedWith (choiceBoth rejectsBoth)
  intro answer w e sig b j p n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) p ProcessRun.lm.procFsCapOff = 0
  · exact denied replyBoth answer ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,app,rp,nb,long,_⟩ := openResult ent call nr cap next.order (.inl next.user)
  obtain ⟨s,_,seen,r,h,arr,_,z,v,res,selected,ret,vm⟩ :=
    selectedRootResult ent call nr cap next.order next.user
  have eq := unique seen app
  subst s
  refine wide replyBoth answer ent call cov next le rp nb long ?_
  refine readBoth (m := v.ram) (vm.mem.mono fun _ hp => hp.input) ?_
  have start : both z.ram := by
    refine readBoth (m := (view h).ram) (res.frame.mono ?_) (arrivedBoth arr old)
    intro q hq
    refine ⟨hq.input,?_⟩
    unfold FsRun.Records at hq
    unfold Scratch Window
    omega
  rcases ret with early | ⟨y,u,i,d,hs,access,hi,cause,out⟩
  · refine readBoth (early.ram.mono ?_) start
    intro q hq
    unfold FsRun.Records at hq
    unfold Scratch Window
    omega
  have prior : both y.ram := by
    refine readBoth ((splitStores hs).mono ?_) start
    intro q hq hit
    unfold FsRun.Records at hq
    unfold Window at hit
    omega
  have src := OpenResult.origin arr (domainAtIssued ent call).next res hs access
  cases out with
  | full _ exst ex =>
    obtain ⟨a,af,back⟩ := ex
    rw [back.ram]
    apply exhaustedBoth hi af
    rcases cause with ⟨_,present⟩ | ⟨_,made⟩
    · rw [present.tail.ram]; exact prior
    rw [made.tail.created] at exst
    exact absurd exst (by decide)
  | undo _ created failure =>
    rcases cause with ⟨_,present⟩ | ⟨_,made⟩
    · exact (created (by rw [present.tail.created]; decide)).elim
    have init := OpenResult.allocated hs made
    have lo := freeIndex ent.src.resources.tables made.positive ((src.before i hi).id.trans init.free)
    exact undoBoth lo hi failure (allocatedBoth hs made src.next prior).1
  | ok _ success =>
    rcases cause with ⟨idx,present⟩ | ⟨_,made⟩
    · have was : both u.ram := by rw [present.tail.ram]; exact prior
      refine installBoth hi success ?_ was
      intro high zero
      rw [present.tail.ram] at zero
      have free := (src.before i hi).id.trans zero
      let a : Inode := ⟨i,hi⟩
      have index := src.ino.trans idx
      have selectedId : a.val = (memLoad z.ram 0x123fee4 32).toNat := by
        rw [index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      obtain ⟨empty,noPath,cwd,dirEq,absent⟩ := selected hs.ok a high selectedId free
      obtain ⟨above,live,positive,refs⟩ := detachedCwd ent call old.1 dirEq absent
      have diff : a ≠ cwd := by
        intro same
        apply live
        rw [← same]
        exact free
      have none : count (traceWith e sig b j).cpu.external a = 0 := by
        have small : ¬ 0 < count (traceWith e sig b j).cpu.external a :=
          fun pos => (old.1.2 a high).2 pos free
        omega
      have mode : inoMode (traceWith e sig b j).cpu.external i = inoMode y.ram i :=
        src.before i hi 16 32 (by decide)
      have used := nonzeroMode present.auth.allowed present.auth.nonzero
      obtain ⟨ax,o,_,file,pos,_⟩ := published hi success vm
      have kept := (OpenResult.installed hi success vm).2.1.id
      rw [present.tail.ram] at kept
      exact neither (.inr ⟨w,e,sig,b,j,p,n,ip,l,t,ent,call,nr,cov,next,le,app,noPath,old,
        cwd,above,dirEq.symm,absent,live,positive,refs,
        a,o,d,high,diff,none,free,fun z => used (mode.symm.trans z),old.2 a high free,
        ax,file,pos,kept.symm.trans zero,z,empty,index,r,h,arr,res⟩)
    obtain ⟨fresh,live⟩ := allocatedBoth hs made src.next prior
    exact installBoth hi success (fun _ => live) fresh

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
