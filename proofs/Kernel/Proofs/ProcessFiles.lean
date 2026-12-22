import Kernel.Spec.Guarantees.ProcessView.Files
import Kernel.Proofs.FsRunIsolation
import Kernel.Proofs.PrepMapRead
import X86Proofs.Program.ReadWrite.LE

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {w : InitialWorld} {u : Inode} {j : Nat}

theorem packedName (name : List UInt8) (len : name.length ≤ 60) (nz : 0 ∉ name)
    (value : BitVec (8 * (name.length + 1)))
    (bytes : ∀ i : Fin (name.length + 1), value.toNat / 256 ^ i.val % 256 =
      (name[i.val]?.getD 0).toNat)
    (read : memLoad m (inode u + 40) (8 * (name.length + 1)) = value) : nameAt m u name := by
  have all (i : Nat) (hi : i < name.length + 1) :
      ramReadByte m (inode u + BitVec.ofNat 64 (40+i)) = name[i]?.getD 0 := by
    have h := bytes ⟨i,hi⟩
    rw [← read, memLoad_toNat, leNat_byte _ _ hi] at h
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact UInt8.toNat_inj.mp h
  refine ⟨len,nz,?_,?_⟩
  · simpa using all name.length (by omega)
  · intro i hi
    simpa [hi] using all i (by omega)

theorem keyPath (key : FsRun.Protected w m) :
    AtPath m [[115,101,99,114,101,116],[97,112,105,95,116,111,107,101,110]] 2 := by
  have dir : AtPath m [[115,101,99,114,101,116]] 1 := by
    refine .child (path := []) (name := [115,101,99,114,101,116]) .root ?_
      (by decide) ?_ ?_ ?_ ?_
    · have mode0 : ramReadU32 m (inode 0 + 16) = 0x41ed :=
        UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans key.root_mode)
      rw [mode,mode0]; decide
    · have id : generation m 1 = 2 := (PrepMap.load64 m (by decide)).symm.trans key.dir_id
      rw [id]; decide
    · exact UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans key.dir_nlink)
    · have up : ramReadU32 m (inode 1 + 24) = 0 :=
        UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans key.dir_parent)
      rw [parent,up]; rfl
    · exact packedName _ (by decide) (by decide) 0x00746572636573 (by decide) key.dir_name
  refine .child (name := [97,112,105,95,116,111,107,101,110]) dir ?_
    (by decide) ?_ ?_ ?_ ?_
  · have mode1 : ramReadU32 m (inode 1 + 16) = 0x41ed :=
      UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans key.dir_mode)
    rw [mode,mode1]; decide
  · have id : generation m 2 = 3 := (PrepMap.load64 m (by decide)).symm.trans key.key_id
    rw [id]; decide
  · exact UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans key.key_nlink)
  · have up : ramReadU32 m (inode 2 + 24) = 1 :=
      UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans key.key_parent)
    rw [parent,up]; rfl
  · exact packedName _ (by decide) (by decide) 0x006e656b6f745f697061 (by decide) key.key_name

theorem keyAttributes (key : FsRun.Protected w m) :
    generation m 2 = 3 ∧ owner m 2 = 0 ∧ mode m 2 = 0o100400 := by
  have own : ramReadU32 m (inode 2 + 20) = 0 :=
    UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans key.key_uid)
  have perm : ramReadU32 m (inode 2 + 16) = 0x8100 :=
    UInt32.toBitVec_inj.mp ((PrepMap.load32 m (by decide)).symm.trans key.key_mode)
  exact ⟨(PrepMap.load64 m (by decide)).symm.trans key.key_id,
    congrArg UInt32.toNat own,congrArg UInt32.toNat perm⟩

theorem keyDenied (key : FsRun.Protected w m) (uid want : Nat) (user : uid ≠ 0)
    (request : want ≠ 0) : ¬ Can m 2 uid want := by
  obtain ⟨_,own,perm⟩ := keyAttributes key
  simp [Can,own,perm,user,Ne.symm request]

theorem noKeyFile (key : FsRun.Protected w m) (o : Description) :
    (ramReadU32 m (Transport.openFileAddr link o.val + 4)).toNat = 1 →
    (ramReadU32 m (Transport.openFileAddr link o.val + 8)).toNat ≠ 2 := by
  have bound := ofileAddr_bounds o.isLt
  intro kind obj
  apply key.no_fd o.val o.isLt
  constructor
  · unfold ofKind
    rw [PrepMap.load32 m (by rw [BitVec.toNat_add,show (4 : Addr).toNat = 4 from rfl]; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    exact BitVec.eq_of_toNat_eq kind
  · unfold ofObj
    rw [PrepMap.load32 m (by rw [BitVec.toNat_add,show (8 : Addr).toNat = 8 from rfl]; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    exact BitVec.eq_of_toNat_eq obj

theorem size_read (m : Ram) (u : Inode) : size m u = (inoSize m u.val).toNat := by
  have bound := inodeAddr_bounds u.isLt
  unfold inoSize
  rw [PrepMap.load64 m (by rw [BitVec.toNat_add,show (8 : Addr).toNat = 8 from rfl]; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
  rfl

theorem block_read (m : Ram) (u : Inode) (hj : j < 2048) :
    (ramReadU32 m (inode u + BitVec.ofNat 64 (104 + 4*j))).toNat =
    (inoBlk m u.val j).toNat := by
  have bound : (blkAddr u.val j).toNat + 4 ≤ 2^30 := by
    unfold blkAddr
    rw [addr_nat (by omega)]
    omega
  unfold inoBlk inode
  rw [PrepMap.load32 m bound,← BitVec.ofNat_add,← Nat.add_assoc]
  rfl

theorem noAlias (hw : valid w) (key : FsRun.Protected w m)
    (fs : RamfsInv FsRun.poolWords m) (other : u ≠ 2) (pos : Nat) (lt : pos < size m u) :
    let page := (ramReadU32 m (inode u + BitVec.ofNat 64 (104 + 4 * (pos / 4096)))).toNat
    page ≠ 0 → ¬ w.inPayload 3
      (c6iMetalLayout.ramfsPool.base + BitVec.ofNat 64 ((page-1)*4096 + pos%4096)) := by
  rw [size_read] at lt
  have sz := fs.size u.val u.isLt
  have idx : pos / 4096 < 2048 := by omega
  have ordinary : u.val ≠ 2 := fun h => other (Fin.ext h)
  dsimp only
  rw [block_read m u idx]
  intro nz secret
  have upper := ((payload_iff hw _ _).mp secret).2.2
  have lower := (key.excl _ _ u.isLt ordinary idx).resolve_left
    (fun zero => nz (congrArg BitVec.toNat zero))
  unfold FsRun.keyPages at lower
  have lim := (inoBlk m u.val (pos / 4096)).isLt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,
    show c6iMetalLayout.ramfsPool.base.toNat = 0x100000000 from rfl] at upper
  omega

end Kernel.Proofs.Direct.ProcessFiles
