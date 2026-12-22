import Kernel.Proofs.ProcessPathSemanticsStep
import Kernel.Proofs.ProcessFileRegularParentSpec

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files (Inode)
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open Kernel.Proofs.Direct.ProcessPath (Answer AtIndex ScanResult parsedRam output)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {x y z : View} {s ret : Addr} {i : Fin 16} {j k r n t : Nat}
    {cur v : BitVec 32} {m out : Ram}

def CurrentLive (x : View) (i : Fin 16) (cur : BitVec 32) : Prop :=
  ∀ {m : Ram}, MetaAgree m x.ram → Parents m →
    ∀ {d : Inode}, d.val = (Resolve.cwd x.ram i).toNat → inoId m d.val ≠ 0 →
      inoId m cur.toNat ≠ 0

theorem CurrentLive.initial : CurrentLive x i (ProcessPath.start x y i) := by
  intro m _ parents d ix cwdLive
  unfold ProcessPath.start startAt
  split
  · exact parents.root.1
  · rw [← ix]
    exact cwdLive

theorem CurrentLive.next (live : CurrentLive x i cur)
    (keep : ∀ {m : Ram}, MetaAgree m x.ram → Parents m →
      inoId m cur.toNat ≠ 0 → inoId m v.toNat ≠ 0) : CurrentLive x i v := by
  intro m agree parents d ix cwdLive
  exact keep agree parents (live agree parents ix cwdLive)

theorem liveTag (hv : cur.toNat < 256) (dir : curIsDir x.ram cur.toNat)
    (agree : MetaAgree m x.ram) : DirTag m ⟨cur.toNat,hv⟩ := by
  change inoMode m cur.toNat &&& 0xf000 = 0x4000
  rw [agree.mode hv]
  exact dir

theorem liveUp (hv : cur.toNat < 256) (dir : curIsDir x.ram cur.toNat)
    (agree : MetaAgree m x.ram) (parents : Parents m) :
    inoId m (inoParent x.ram cur.toNat).toNat ≠ 0 := by
  obtain ⟨p,idx,hp,_⟩ := parents.up _ (liveTag hv dir agree)
  change (inoParent m cur.toNat).toNat = p.val at idx
  rw [← agree.parent hv,idx]
  exact hp.1

theorem liveHit (E : Env x y s ret i j) (p : ProcessPath.Parsed x y i j cur k r n)
    (hit : scanRes (parsedRam x y r n) cur x.regs[9] 255 1 = some t)
    (agree : MetaAgree m x.ram) : inoId m t ≠ 0 := by
  obtain ⟨_,hi,⟨id,_,_⟩,_⟩ := ProcessPath.scan_hit (by decide) hit
  rw [inodes_id (p.inodes E) hi,← agree.id hi] at id
  exact id

def LiveAnswer (x y : View) (i : Fin 16) (j : Nat) (out : Ram) : Prop :=
  Answer x y i j out ∧ ∀ z : View, z.ram = out → LivePost x z i

theorem CurrentLive.answer (live : CurrentLive x i cur) (loc : AtIndex x y i j cur k)
    (sl : Slashes y.ram x.regs[2] k j) (hv : cur.toNat < 256)
    (ino : memLoad out x.regs[8] 32 = cur) (nul : memLoad out x.regs[9] 8 = 0) :
    LiveAnswer x y i j out := by
  refine ⟨loc.answer sl hv ino nul,fun z ram => ⟨?_,?_⟩⟩
  · intro _ ne
    exact (ne (by rw [ram,nul])).elim
  · intro _ m agree parents d ix cwdLive u idx
    rw [ram,ino] at idx
    rw [idx]
    exact live agree parents ix cwdLive

theorem namedLive (E : Env x y s ret i j) (hv : cur.toNat < 256)
    (p : ProcessPath.Parsed x y i j cur k r n) (scan : ScanResult x y r n cur v)
    (ram : z.ram = output x out cur v) : LivePost x z i := by
  constructor
  · intro _ _ m agree
    rw [ram,output,read_past (l := 32) _ _ _ _ 32 E.inoDir,
      read_back (k := 32) _ _ _ (by decide) (by decide)]
    exact ⟨⟨cur.toNat,hv⟩,rfl,liveTag hv p.dir agree⟩
  · intro _ m agree _ _ _ _ u idx
    rw [ram,output,read_back (k := 32) _ _ _ (by decide) (by decide)] at idx
    rcases scan with ⟨miss,_⟩ | ⟨_,hit⟩
    · rw [miss] at idx
      change u.val = 4294967295 at idx
      have := u.isLt
      omega
    · rw [idx]
      exact liveHit E p hit agree

theorem liveError (err : z.regs[0] ≠ 0) : LivePost x z i :=
  ⟨fun ok => (err ok).elim,fun ok => (err ok).elim⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
