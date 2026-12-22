import Kernel.Proofs.ProcessFileBytesVectorPhase
import Kernel.Proofs.ProcessFileBytesVectorOffset
import Kernel.Proofs.ProcessFileBytesVectorInner
import Kernel.Proofs.ProcessFileBytesVectorPost
import Kernel.Proofs.ProcessFileBytesVectorEnds

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Vector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open SlotModel.VectorIO (Env)
open SlotModel.VectorIO.Writev (WRound Caller WAtExit byteInner bytePost byteExit)
open SlotModel.VectorIO.Writev.File (Chosen advance)
open SlotModel.DwordCompare.Write (filePos fileIndex)
open ProcessFiles.WriteLeaf (CheckedBlocks)
open ProcessView.Files (Inode Description File)
open Kernel.Proofs.ProcessFileBytesVectorReplay.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File (enter)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {i : Fin 16} {fd : Fin 32} {o : Description} {u : Inode} {x : View}
    {t : Addr} {j l a offset desc : Nat}

abbrev Answer (s : TraceStates) (j a offset : Nat) : Resume.Post := fun l c =>
  c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧
    Transfer s j l a offset (bytes (view c).regs[0])

theorem finish (he : EnvValid c6iMetalLayout e) (caller : Caller t 0x200cae x)
    (cover : CoveredPrefix e sig b l)
    (fs : RamfsInv FsRun.poolWords (traceWith e sig b l).cpu.external)
    (ready : SlotModel.HighCert.Ready w e (traceWith e sig b l))
    (seg : SlotModel.Trap.Segments (traceWith e sig b l))
    (kc : SysTransition.kernelCode (traceWith e sig b l).cpu.CS)
    (ex : WAtExit w t 0x200cae x (view (traceWith e sig b l)))
    (history : Transfer (traceWith e sig b) j l a offset (bytes (view (traceWith e sig b l)).regs[12])) :
    Resume.PrefixPlan e sig SlotModel.VectorIO.Writev.File.Prior l (traceWith e sig b l)
      (Answer (traceWith e sig b) j a offset) := by
  apply (phase cover fs (byteExit he caller ready seg kc ex)).weaken
  rintro m c ⟨_,_,_,tail,priv,pc,reg⟩
  exact ⟨priv,pc,by rw [reg]; exact history.extend tail⟩

theorem loop (he : EnvValid c6iMetalLayout e) (caller : Caller t 0x200cae x)
    (env : Env i t x) (small : x.regs[1].toNat ≤ 16) (deep : 0x1220070 ≤ t.toNat)
    (choice : Chosen i fd o x) :
    ∀ (fuel k l : Nat) (acc : Addr), x.regs[1].toNat - k = fuel →
      CoveredPrefix e sig b l →
      SlotModel.HighCert.Ready w e (traceWith e sig b l) →
      SlotModel.Trap.Segments (traceWith e sig b l) →
      SysTransition.kernelCode (traceWith e sig b l).cpu.CS →
      WRound w i t 0x200cae x k acc (view (traceWith e sig b l)) →
      File (traceWith e sig b l) i desc o u →
      CheckedBlocks (traceWith e sig b l).cpu.external →
      (filePos (traceWith e sig b l).cpu.external o).toNat = offset + acc.toNat →
      acc.toNat ≤ k * 4096 →
      Transfer (traceWith e sig b) j l u.val offset acc.toNat →
      Resume.PrefixPlan e sig SlotModel.VectorIO.Writev.File.Prior l (traceWith e sig b l)
        (Answer (traceWith e sig b) j u.val offset) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k l acc count _ _ _ _ r
    have := r.lt
    omega
  | succ fuel ih =>
    intro k l acc count cover ready seg kc r held blocks pos bound prior
    have room : k < 16 := Nat.lt_of_lt_of_le r.lt small
    apply (phase cover r.tables.boot.fs (enter he env small deep ready seg r kc)).bind
    rintro m d ⟨actualD,covD,_,pre,⟨trail,inn,same⟩,kd,_,_,entry⟩
    subst d
    obtain ⟨fileD,blD,posD⟩ := stackOffset ready.world held blocks entry
    obtain ⟨n,v,run⟩ := byteInner (sig := sig) (j := m) he env choice trail.1 trail.2.1
      inn same kd blD.toBlocks.toOwned
    apply run.history.toPrefix.bind
    rintro h f ⟨steps,long,tr,bk,kf,scalar,ax,marked,last,z,result,returned,mt⟩
    obtain ⟨covF,actualF,_⟩ := steps.traced rfl covD
    subst f
    have element := Transfer.scalar (by omega : m ≤ h) covD inn.src blD.toBlocks
      marked last result returned mt
    have index : fileIndex (view (traceWith e sig b m)) o = u.val := ProcessFiles.object_at fileD
    rw [index,posD,pos,← ax] at element
    have written := (prior.extend pre).trans element
    obtain ⟨cost,path⟩ := bytePost (sig := sig) (j := h) he env small tr.1 tr.2.1 r bk scalar kf
    apply (phase covF bk.tables.boot.fs path).bind
    rintro q g ⟨actualG,covG,fsG,tail,after,kg,gap,stop⟩
    subst g
    have full := written.extend tail
    rcases stop with ⟨sign,next⟩ | ⟨ex,eq⟩
    · have ok : 0 ≤ v.toInt := by
        rw [ax,BitVec.msb_eq_toInt,decide_eq_false_iff_not] at sign
        exact Int.not_lt.mp sign
      obtain ⟨fileF,blF,posF⟩ := nextOffset inn.src fileD blD result returned mt ok
      obtain ⟨fileG,blG,posG⟩ := stackOffset ready.world fileF blF gap
      have add := bytes.add bound room scalar sign
      refine ih (k+1) q _ (by omega) covG after.1 after.2.1 kg next fileG blG ?_
        (advance scalar sign bound room) ?_
      · rw [posG,posF,posD,pos,add,ax,bytes.ok ok,Nat.add_assoc]
      rw [add]
      exact full
    apply finish he caller covG fsG after.1 after.2.1 kg ex
    rw [eq,bytes.finish bound room scalar]
    exact full

end Kernel.Proofs.Direct.ProcessFileBytes.Vector
