import Kernel.Proofs.ProcessFilesWriteLeafLive
import Kernel.Proofs.ProcessFilesWriteLeafTables

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.DwordCompare.Write (Source RawPost position fileIndex)
open ProcessView.Files (Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {x z : View} {i : Fin 16} {s ret : Addr} {w : InitialWorld} {m r : Ram}

private theorem liveRows (old : Regular.LiveTables m) (same : FsRun.SameChannels m r)
    (ids : ∀ u : Inode, inoId r u.val = inoId m u.val)
    (mode : ∀ u : Inode, inoMode r u.val = inoMode m u.val)
    (nodes : ∀ u : Inode, inoId r u.val ≠ 0 → Regular.Node r u)
    (pos : ∀ k, (position m k).toNat < 2^63 → (position r k).toNat < 2^63) :
    Regular.LiveTables r := by
  refine ⟨nodes,?_⟩
  intro k busy u key active
  obtain ⟨refs,tag,obj⟩ := rowTransport same k
  rw [ids u] at active
  have row := old.rows k (fun zero => busy (refs.symm.trans zero)) u
    ((congrArg BitVec.toNat obj).trans key) active
  unfold Regular.Row
  rw [mode u,← tag]
  exact ⟨fun file => ⟨(row.1 file).1,pos k (row.1 file).2⟩,row.2⟩

theorem finalLive (src : Source w i s ret x) (old : Regular.LiveTables x.ram)
    (post : Final w x i s ret z) : Regular.LiveTables z.ram := by
  rcases post.1 with low | ⟨o,v,out,_,limit⟩
  · have eq := MetaAgree.of_agreeOn (FsRun.metadata_agreement (lowMetadata src.area low))
      (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])
    refine liveRows old (RawPost.tables src (.inl low)).2 (fun u => (eq.id u.isLt).symm)
      (fun u => (eq.mode u.isLt).symm) ?_ (lowBound src low)
    intro u h
    rw [← eq.id u.isLt] at h
    unfold Regular.Node
    rw [← eq.mode u.isLt,← eq.size u.isLt]
    exact old.nodes u h
  have mode (u : Inode) : inoMode z.ram u.val = inoMode x.ram u.val := by
    have := inodeAddr_bounds u.isLt
    apply (headerFrame src out u).load
    exact Inside.plus (k := 16) (by omega) (by omega)
      fun _ lo hi => ⟨by unfold Window; omega,fun _ => by unfold Window; omega⟩
  refine liveRows old out.channels (writtenId src out) mode ?_ (writtenBound src out limit)
  intro u active
  have := inodeAddr_bounds u.isLt
  unfold Regular.Node
  rw [mode u]
  rw [writtenId src out u] at active
  by_cases selected : u.val = fileIndex x o
  · obtain ⟨d,_,slot⟩ := out.reg.slot
    have live := src.tables.balanced.holds i d o ((FsRun.slot_read _ _ _).symm.trans slot)
    have busy : (openFile x.ram o).refs ≠ 0 := by
      rw [FsRecovery.file_refs]
      exact fun zero => live (UInt32.toNat_inj.mp zero)
    exact .inl (((old.rows o busy u selected.symm active).1 out.reg.tag).1)
  have size : inoSize z.ram u.val = inoSize x.ram u.val := by
    apply (headerFrame src out u).load
    exact Inside.plus (k := 8) (by omega) (by omega)
      fun _ lo hi => ⟨by unfold Window; omega,fun same => (selected same).elim⟩
  rw [size]
  exact old.nodes u active

variable [Kernel.Proofs.NetworkConfig]

theorem livePlan (fr : Regular.Framed Regular.LiveTables) : LivePlan := by
  intro w e sig a i s ret k C he hw Ci src ready seg kc
  obtain ⟨n,pos,track⟩ := finalTrack hw Ci src
  have park := track.toP.mono
    (K' := SlotModel.SysTransition.NonRow SlotModel.SysTransition.ParkKeep)
    (fun _ hp => SlotModel.SysTransition.NonRow.phys hp)
  refine ⟨n,pos,(SlotModel.SysTransition.followCodeK (i := k)
    (SlotModel.SysTransition.ATrackTP.trapCodeR (e := e) (sig := sig) park)
    (SlotModel.Trap.handler he) ready seg (.refl _) (.refl _)
    (SlotModel.HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => SlotModel.SysTransition.TameKcR.pause p fun _ hp => hp.1.nmi) kc).weaken ?_⟩
  rintro _ c ⟨⟨_,rd,sg,kept,dk,cache,back,z,post,rel,stable⟩,code⟩
  refine ⟨⟨⟨rd,sg,kept,dk,cache,back,z,post.counted.raw,rel,stable⟩,code⟩,?_⟩
  intro old
  exact fr (rel.direct.mem.mono fun _ hp => FsRun.Records.input hp) (finalLive src old post)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
