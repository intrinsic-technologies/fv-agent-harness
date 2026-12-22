import Harness.Proofs.ToolsSharedStorage

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness KernelRamfs
open _root_.JobChannel.Harness.Workspace (Inode Owner Request Attempt Op Edit)

variable {r : KernelRun} {k l j : Nat} {m m' : Ram} {s : Workspace.State}
  {x y : FsNames} {op : KernelOp} {i : Inode} {u : Slot} {e : Edit}
  {req : Request} {ops : List KernelOp} {init : Workspace.Initial}

def Grant (m : Ram) (u : Slot) (want : Nat) :=
  Low.Ramfs.perm (Low.Ramfs.mode m u) (Low.Ramfs.owner m u) 2 (BitVec.ofNat 32 want) = 1

theorem modeBits (m : Ram) (u : Slot) : mode m u = (Low.Ramfs.mode m u).toNat := by
  rw [mode,Pipes.bits]; rfl

theorem ownerBits (m : Ram) (u : Slot) : uid m u = (Low.Ramfs.owner m u).toNat := by
  rw [uid,Pipes.bits]; rfl

theorem Grant.permission {want : Nat} (h : Grant m u want) (small : want < 2^32) :
    perm m u UID_TOOLS want = true := by
  unfold Grant Low.Ramfs.perm at h
  have cond {P : Prop} [Decidable P] (h : (if P then (1 : Low.Word) else 0) = 1) : P := by
    by_cases ok : P
    · exact ok
    · rw [ite_eq_right ok] at h; contradiction
  have eq := cond h
  · have bits := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at bits
    rw [perm,modeBits,ownerBits,beq_iff_eq]
    by_cases owner : Low.Ramfs.owner m u = 2
    · rw [ite_eq_left owner,BitVec.toNat_ushiftRight] at bits
      rw [owner,ite_eq_left (by decide)]
      exact bits
    · rw [ite_eq_right owner] at bits
      rw [ite_eq_right (by intro eq; exact owner (BitVec.eq_of_toNat_eq eq.symm))]
      exact bits

def AtName (m : Ram) (path : Workspace.Name) (P : Slot → Prop) :=
  (¬ ∃ u, AtPath m path u) ∨ ∃ u, AtPath m path u ∧ P u

theorem AtName.get {path : Workspace.Name} {P : Slot → Prop}
    (inv : RamfsConcreteInv m) (h : AtName m path P) (hit : AtPath m path u) : P u := by
  rcases h with no | ⟨v,hv,p⟩
  · exact (no ⟨u,hit⟩).elim
  · exact inv.unique _ _ _ hv hit ▸ p

def DirectoryGrant (m : Ram) (path : Workspace.Name) :=
  AtName m path fun i => ∃ p : Slot, parent m i = p.val ∧ Grant m p 3

theorem DirectoryGrant.move {path : Workspace.Name} (inv : RamfsConcreteInv m)
    (h : DirectoryGrant m path) : MayMove m UID_TOOLS path := by
  intro i p hit par
  obtain ⟨q,eq,perm⟩ := AtName.get inv h hit
  cases Fin.ext (par.symm.trans eq : p.val = q.val)
  exact perm.permission (by decide)

def Rights (m : Ram) : Op → Prop
  | .openFile _ path flags _ => 0 < openWant flags ∧ AtName m path (fun u => Grant m u (openWant flags))
  | .chmod path _ => AtName m path (fun u => Low.Ramfs.owner m u = 2)
  | .unlink path => DirectoryGrant m path
  | .rename src dst => DirectoryGrant m src ∧ DirectoryGrant m dst
  | .exec path _ => AtName m path (fun u => Grant m u 1)
  | _ => True

theorem Rights.checked {act : Op} (h : Rights m act) (inv : RamfsConcreteInv m) :
    Checked m UID_TOOLS act := by
  cases act <;> try trivial
  case openFile fd path flags md =>
    refine ⟨h.1,fun i hit => (AtName.get inv h.2 hit).permission ?_⟩
    unfold openWant; split <;> split <;> decide
  case chmod => exact fun i hit => by rw [ownerBits,AtName.get inv h hit]; rfl
  case unlink => exact DirectoryGrant.move inv h
  case rename => exact ⟨DirectoryGrant.move inv h.1,DirectoryGrant.move inv h.2⟩
  case exec => exact fun i hit => (AtName.get inv h hit).permission (by decide)

end JobChannel.HTTPS.Agent.ToolsShared
