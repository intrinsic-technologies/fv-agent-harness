import Kernel.Proofs.ProcessOutReleaseLive
import Kernel.Proofs.ProcessOutReleaseStores

namespace Kernel.Proofs.Direct.ProcessOutside.Release.Live
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open LoaderBoundary (Avoids AvoidCert)
open ProcessView.Files (Inode)
open Direct.FsRecovery.Inode (Stack cost Exit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Needed (m : Ram) (u : Inode) : Prop :=
  u = 0 ∨ inoId m u.val ≠ 0 ∨ inoSize m u.val ≠ 0

def Kept (P : Addr → Prop) (Q : View → Prop) (p : Addr) : Prop :=
  P p ∨ ∃ u, (∀ y, Q y → Needed y.ram u) ∧ Region u p

def Put : Prop :=
  ∀ {x : View} {i words : Nat} {s dest : Addr}, i < 256 → words ≤ 0x40000 →
    RamfsInv words x.ram → Stack s → dest.toNat < 2^30 →
    x.pc = 0x2032e0 → x.regs[4] = s → x.regs[7].setWidth 32 = BitVec.ofNat 32 i →
    memLoad x.ram s 64 = dest →
    let Q := fun z => Exit x s dest i words z ∧
      z.ram = SlotModel.FsRecovery.Inode.output x.ram s x.regs[5] i
    Avoid.OtherCert (Kept ReapJournal.kept Q) (cost x.ram s x.regs[5] i) x Q

def Cert (P : Addr → Prop) (S : Addr → Form → Prop) (n : Nat) (x : View) (Q : View → Prop) : Prop :=
  Put → Sample → AvoidCert (Kept P Q) S n x Q

theorem area {u : Inode} {p : Addr} (hp : Region u p) : Window 0x222ae0 0x206800 p := by
  have := inodeAddr_bounds u.isLt
  rcases hp with h | h <;> unfold Window at h ⊢ <;> omega

theorem needed {m r : Ram} {u : Inode} (f : Frame (Region u) m r) :
    Needed r u → Needed m u := by
  have b := inodeAddr_bounds u.isLt
  have a : (inodeAddr u.val + 8).toNat = (inodeAddr u.val).toNat + 8 :=
    fieldAddr_toNat u.isLt (c := 8) (by decide)
  have gen : inoId r u.val = inoId m u.val :=
    f.load (a := inodeAddr u.val) (n := 64) ⟨by omega,by omega,fun _ _ _ => .inl (by unfold Window; omega)⟩
  have len : inoSize r u.val = inoSize m u.val :=
    f.load (a := inodeAddr u.val + 8) (n := 64) ⟨by omega,by omega,fun _ _ _ => .inl (by unfold Window; omega)⟩
  unfold Needed
  rw [gen,len]
  exact id

section
variable {P T : Addr → Prop} {n k : Nat} {x : View} {Q R : View → Prop} {S : Addr → Form → Prop}

theorem terminal (h : AvoidCert P S n x Q) (q : Sample) : ∃ y, Q y ∧ Frame P x.ram y.ram := by
  induction h with
  | done h => exact ⟨_,h,.refl _⟩
  | issue _ _ _ safe _ ih =>
    obtain ⟨y,hy,f⟩ := ih q
    exact ⟨y,hy,(SlotModel.SysTransition.journalFrame _ (safe q).2).trans f⟩

theorem Cert.bind (h : Cert P S n x Q) (next : ∀ y, Q y → Cert P S k y R) :
    Cert P S (n+k) x R := by
  intro put sample
  have sub : ∀ p, Kept P R p → Kept P Q p := by
    rintro p (hp | ⟨u,live,hp⟩)
    · exact .inl hp
    refine .inr ⟨u,?_,hp⟩
    intro y hy
    obtain ⟨z,hz,f⟩ := terminal (next y hy put sample) sample
    exact needed (f.mono fun _ hit => .inr ⟨u,live,hit⟩) (live z hz)
  exact ((h put sample).mono sub).bind fun y hy => next y hy put sample

theorem Cert.mono (h : Cert P S n x Q) (sub : ∀ p, T p → P p) : Cert T S n x Q :=
  fun put sample => (h put sample).mono fun p hp => Or.imp_left (sub p) hp

end

variable {P : Addr → Prop}

theorem Cert.done {S : Addr → Form → Prop} {x : View} {Q : View → Prop} (q : Q x) :
    Cert P S 0 x Q :=
  fun _ _ => .done q

theorem Cert.weaken {S : Addr → Form → Prop} {n : Nat} {x : View} {Q R : View → Prop}
    (h : Cert P S n x Q) (f : ∀ y, Q y → R y) : Cert P S n x R := by
  intro put sample
  apply ((h put sample).weaken f).mono
  rintro p (hp | ⟨u,live,hp⟩)
  · exact .inl hp
  exact .inr ⟨u,fun y hy => live y (f y hy),hp⟩

theorem safeAt {xs : List (Addr × UInt8)} {Q : View → Prop} (m : Ram) (h : Safe P xs) :
    Avoids (Kept P Q) xs := by
  refine ⟨(h m).1,?_⟩
  rintro p v mem (hp | ⟨u,_,hp⟩)
  · exact (h m).2 p v mem (.inl hp)
  let r := memStore m (inodeAddr u.val + 28) 1#32
  have link : inoNlink r u.val = 1 := read_back _ _ _ (by decide) (by decide)
  exact (h r).2 p v mem (.inr ⟨u.val,u.isLt,.inr ⟨.inr (by rw [link]; decide),hp⟩⟩)

theorem Cert.issue {S : Addr → Form → Prop} {n : Nat} {x : View} {Q : View → Prop}
    {pc : Addr} {op : Form} (site : S pc op) (ip : x.pc = pc) (guard : op.guard x)
    (safe : ∀ q, Safe P (op.eval x q).write.journal)
    (cont : ∀ q, Cert P S n ((op.eval x q).apply x) Q) :
    Cert P S (n+1) x Q :=
  fun put sample => .issue site ip guard (fun q => safeAt x.ram (safe q))
    fun q => cont q put sample

theorem sites {S V : Addr → Form → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : Cert P S n x Q) (f : ∀ pc op, S pc op → V pc op) : Cert P V n x Q :=
  fun put sample => SlotModel.FsRecovery.SysClose.avoid_sites (h put sample) f

theorem inodePut {x : View} {i words : Nat} {s dest : Addr}
    (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) (st : Stack s)
    (low : dest.toNat < 2^30) (pc : x.pc = 0x2032e0) (sp : x.regs[4] = s)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (ret : memLoad x.ram s 64 = dest) :
    Cert ReapJournal.kept Avoid.OtherSite (cost x.ram s x.regs[5] i) x
      (fun z => Exit x s dest i words z ∧
        z.ram = SlotModel.FsRecovery.Inode.output x.ram s x.regs[5] i) :=
  fun put _ => put hi hw inv st low pc sp arg ret

section
open X86.Helpers SlotModel SlotModel.FsRecovery.Close
open Kernel.Proofs.KernelObjects.FdPipe
open scoped X86.Runtime.Syntax X86.Machine.Hardware

theorem callInode
    {x : View} {o : BitVec 32} {j : Fin 128} {s : Addr}
    (pc : x.pc = 0x20225b) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (Linked.fileField j 8) 32 = o) (hi : o.toNat < 256)
    (sp : x.regs[4] = s) (st : Room s 16) :
    Cert ReapJournal.kept Avoid.OtherSite 4 x (Called x s o.toNat) := by
  intro _ _
  have prev := (st.inode (by decide)).prev
  have prev' : (s - 8#64).toNat = s.toNat - 8 := prev
  have bounds := st
  unfold Room at bounds
  apply AvoidCert.atPc pc
  slot_avoid_step (Avoid.markOther _ _ ip20225b rfl Mx.unchanged rfl) with [row,obj_ea,arg]
  · exact (SlotModel.FsRecovery.Close.file j (by decide : 8 ≤ 8)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Avoid.markOther _ _ ip202262 rfl Mx.unchanged rfl) with [arg,Form.mulImm32,Direct.Form.mul_value]
  slot_avoid_step (Avoid.markOther _ _ ip202269 rfl Mx.unchanged rfl) with
    [decMem32,inode_ea,Direct.RandomRun.dec_value]
  · exact refsRoom hi
  · exact safeAt x.ram (Release.refs hi (refsOffset hi))
  refine AvoidCert.call (Avoid.markOther _ _ ip20226f rfl Mx.unchanged rfl) 0x2032e0 0x202274
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [sp]; exact st.save (by decide)
  · refine safeAt x.ram (Release.above ?_ ?_) <;> simp [sp] <;> omega
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rw [sp]
    rfl

end

end Kernel.Proofs.Direct.ProcessOutside.Release.Live
