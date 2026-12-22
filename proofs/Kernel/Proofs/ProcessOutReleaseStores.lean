import Kernel.Proofs.ProcessOutReleaseCleanup
import Kernel.Proofs.VisitDupFilePlan

namespace Kernel.Proofs.Direct.ProcessOutside.Release
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open Kernel.Proofs.KernelObjects.FdPipe.Linked
open LoaderBoundary (Avoids AvoidCert)
open NetRun.DenialVisit (Widen)
open SlotModel.FsRecovery.Close (ReleaseAll ReleaseP)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Safe (P : Addr → Prop) (xs : List (Addr × UInt8)) : Prop :=
  ∀ m, Avoids (Protect P m) xs

variable {P T : Addr → Prop} {xs : List (Addr × UInt8)}

theorem Safe.nil : Safe P [] := fun _ => .nil

theorem Safe.mono (h : Safe P xs) (sub : ∀ p, T p → P p) : Safe T xs :=
  fun m => (h m).mono fun p hp => hp.elim (fun hit => .inl (sub p hit)) Or.inr

theorem Cert.issue {S : Addr → Form → Prop} {n : Nat} {x : View} {Q : View → Prop}
    {pc : Addr} {op : Form} (site : S pc op) (ip : x.pc = pc) (guard : op.guard x)
    (safe : ∀ q, Safe P (op.eval x q).write.journal)
    (cont : ∀ q, Cert P S n ((op.eval x q).apply x) Q) :
    Cert P S (n+1) x Q := by
  intro put
  refine .issue site ip guard (fun q => safe q x.ram) ?_
  intro q
  have f : Frame (Stable x.ram) x.ram ((op.eval x q).apply x).ram :=
    SlotModel.SysTransition.journalFrame (z := (op.eval x q).write) _
      (fun a v mem hp => (safe q x.ram).2 a v mem (.inr hp))
  exact (cont q put).mono fun _ hp => hp.elim Or.inl (fun a => .inr (a.next f))

private theorem check {a : Addr} {k : Nat} {v : BitVec k}
    (old : Avoids P (Write.store a v).journal) (hi : a.toNat + k/8 ≤ 2^64)
    (miss : ∀ m p, Window a.toNat (k/8) p → ¬ Stable m p) :
    Safe P (Write.store a v).journal := by
  intro m
  have other : Avoids (Stable m) (Write.store a v).journal := .store old.1 (miss m) hi
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (other.2 p b mem)⟩

private theorem elsewhere {a : Addr} {k : Nat} {v : BitVec k}
    (old : Avoids P (Write.store a v).journal) (hi : a.toNat + k/8 ≤ 2^64)
    (sep : a.toNat + k/8 ≤ 0x222ae0 ∨ 0x4292e0 ≤ a.toNat) :
    Safe P (Write.store a v).journal := by
  apply check old hi
  intro _ p hp h
  have loc := h.area
  unfold Window at hp loc
  omega

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Safe ReapJournal.kept (Write.store a v).journal :=
  elsewhere (ReapJournal.above lo hi) (by omega) (.inr (by omega))

theorem fdArea {a : Addr} {n : Nat} {v : BitVec n} (i : Fin 16)
    (lo : 0x20d210 + 912 * i.val + 776 ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 0x20d210 + 912 * i.val + 904) :
    Safe (Widen ReleaseAll) (Write.store a v).journal :=
  elsewhere (SlotModel.FsRecovery.Close.Reap.avoid_fdArea i lo hi) (by omega) (.inl (by omega))

theorem fileStore {n : Nat} {v : BitVec n} (j : Fin 128) {off : Nat}
    (small : off < 24) (bound : off + n/8 ≤ 24) :
    Safe (Widen ReleaseAll) (Write.store (fileField j.val off) v).journal := by
  have := fileField_toNat (i := j.val) (off := off) (by omega)
  exact elsewhere (SlotModel.FsRecovery.Close.Reap.avoid_fileField j small bound)
    (by omega) (.inl (by omega))

theorem pipe {p n : Nat} {v : BitVec n} (hp : p < 16) {off : Nat}
    (lo : 4 ≤ off) (hi : off + n/8 ≤ 12) :
    Safe (Widen ReleaseAll) (Write.store (pipeField p off) v).journal := by
  have := pipeField_toNat (i := p) (off := off) (by omega)
  exact elsewhere (SlotModel.FsRecovery.Close.Reap.avoid_pipeField hp lo hi)
    (by omega) (.inl (by omega))

theorem pipeRow {p : Nat} {U : Fin 4 → Prop} {n : Nat} {v : BitVec n} (hp : p < 16) {off : Nat}
    (lo : 4 ≤ off) (hi : off + n/8 ≤ 20) (out : ∀ q : Fin 4, q.val = p → ¬ U q) :
    Safe (Widen (ReleaseP U)) (Write.store (pipeField p off) v).journal := by
  have := pipeField_toNat (i := p) (off := off) (by omega)
  exact elsewhere (SlotModel.FsRecovery.Close.Reap.avoid_pipeRow hp lo hi out)
    (by omega) (.inl (by omega))

theorem used {p : Nat} {U : Fin 4 → Prop} {v : BitVec 32} (hp : p < 16)
    (out : ∀ q : Fin 4, q.val = p → ¬ U q) :
    Safe (Widen (ReleaseP U)) (Write.store (pipeField p 0) v).journal := by
  have := pipeField_toNat (i := p) (off := 0) (by omega)
  exact elsewhere (SlotModel.FsRecovery.Close.Reap.avoid_used hp out) (by omega) (.inl (by omega))

open Direct.ProcessRun (fieldAddr field_nat)

theorem cwd (i : Fin 16) (v : BitVec 32) :
    Safe ReapJournal.kept (Write.store (fieldAddr i 724) v).journal := by
  have := field_nat i (off := 724) (by decide)
  exact elsewhere (ReapJournal.cwdWord i v) (by omega) (.inl (by omega))

theorem refs {a : Addr} {i : Nat} {v : BitVec 32} (hi : i < 256)
    (off : a.toNat = (inodeAddr i).toNat + 32) : Safe ReapJournal.kept (Write.store a v).journal := by
  have := inodeAddr_bounds hi
  apply check (ReapJournal.inodeStore (by omega) (by omega) (by omega)) (by omega)
  rintro m p hp ⟨j,hj,h⟩
  by_cases eq : i = j
  · subst j
    rcases h with h | ⟨_,h|h⟩ <;> unfold Window at hp h <;> omega
  have apart := inodeAddr_apart hi hj eq
  rcases h with h | ⟨_,h|h⟩ <;> unfold Window at hp h <;> omega

theorem refsWord {c : BitVec 32} (small : c.toNat < 256) (v : BitVec 32) :
    Safe ReapJournal.kept (Write.store (KernelObjects.Proc.inodeRefs c) v).journal :=
  refs small (SlotModel.ProcessRun.openRefs_addr small)

open SlotModel.FsRun.Fcntl (Valid refAddr ref_nat)

theorem dupStack {s : Addr} (area : Inside SlotModel.Workspace s 40) (low : 0x1220000 ≤ s.toNat)
    (a : Addr) (part : s.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.toNat + 40) (v : Addr) :
    Safe (Widen ReleaseAll) (Write.store a v).journal :=
  elsewhere (SlotModel.FsRun.Dup2.Reap.avoidStack area low a part v)
    (by have := area.1; omega) (.inr (by omega))

theorem dupRef {n : BitVec 16} (ok : Valid n) (v : BitVec 32) :
    Safe (Widen ReleaseAll) (Write.store (refAddr n) v).journal := by
  have := ref_nat ok
  have hi := ok.2
  exact elsewhere (SlotModel.FsRun.Dup2.Reap.avoidRef ok v) (by omega) (.inl (by omega))

open Direct.Schedule (cell procTF procTF_nat)
open SlotModel.SysTransition.Driver.Framed (Protected)

theorem frameWord {k : Nat} (i : Fin 16) (hk : k < 22) (v : Addr) :
    Safe Protected (Write.store (cell (procTF i) k) v).journal := by
  have base := procTF_nat i
  have low : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  exact elsewhere (SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedFrameWord i hk v)
    (by omega) (.inl (by omega))

theorem sites {S V : Addr → Form → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : Cert P S n x Q) (f : ∀ pc op, S pc op → V pc op) : Cert P V n x Q :=
  fun put => SlotModel.FsRecovery.SysClose.avoid_sites (h put) f

open Direct.FsRecovery.Inode (Stack cost Exit)

theorem inodePut {x : View} {i words : Nat} {s dest : Addr}
    (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) (st : Stack s)
    (low : dest.toNat < 2^30) (pc : x.pc = 0x2032e0) (sp : x.regs[4] = s)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (ret : memLoad x.ram s 64 = dest) :
    Cert ReapJournal.kept Avoid.OtherSite (cost x.ram s x.regs[5] i) x
      (fun z => Exit x s dest i words z ∧
        z.ram = SlotModel.FsRecovery.Inode.output x.ram s x.regs[5] i) :=
  fun put => (put hi hw inv st low pc sp arg ret).mono fun _ hp =>
    hp.elim Or.inl (Stable.put hi)

section
open X86.Helpers SlotModel SlotModel.FsRecovery.Close
open Kernel.Proofs.KernelObjects.FdPipe
open scoped X86.Runtime.Syntax X86.Machine.Hardware

theorem callInode
    {x : View} {o : BitVec 32} {j : Fin 128} {s : Addr}
    (pc : x.pc = 0x20225b) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (fileField j 8) 32 = o) (hi : o.toNat < 256)
    (sp : x.regs[4] = s) (st : Room s 16) :
    Cert ReapJournal.kept Avoid.OtherSite 4 x (Called x s o.toNat) := by
  intro _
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
  · exact Release.refs hi (refsOffset hi) x.ram
  refine AvoidCert.call (Avoid.markOther _ _ ip20226f rfl Mx.unchanged rfl) 0x2032e0 0x202274
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [sp]; exact st.save (by decide)
  · refine Release.above ?_ ?_ x.ram <;> simp [sp] <;> omega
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

end Kernel.Proofs.Direct.ProcessOutside.Release
