import Kernel.Proofs.FsSyscallResolve
import Kernel.Proofs.FsRecoveryPut

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.FsRun (linked_pipe)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {x y : View} {words : Nat} {s dest : Addr} {j : Fin 128} {U : Fin 4 → Prop}

theorem untag_used (m : Ram) (j : Fin 128) (q : Fin 4) : UsedAt (untag m j) q ↔ UsedAt m q := by
  unfold UsedAt
  rw [used_count,used_count,count,count]
  have a := fileField_toNat (i := j.val) (off := 4) (by omega)
  have b := pipeField_toNat (i := q.val) (off := 0) (by omega)
  unfold untag
  rw [load_apart _ (by omega) (by omega) (by omega)]

theorem lastReturnAvoid {z : View} (one : refs x.ram j = 1) (st : Room s 40)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30)
    (p : Prepared x s j y)
    (r : Resolved y (s-8-8-8) (s-8) (tag x.ram j) (obj x.ram j) words z) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 5 z (PutExit x s dest j words) := by
  have rel : LastEffect x.ram s x.regs[5] x.regs[3] j words z.ram := by
    have h := r.effect
    rw [p.ram] at h
    exact h
  obtain ⟨a,b,c⟩ := released_words st rel
  have ptr := (r.keep 3 (by decide) (by decide)).trans p.ptr
  have sp := (r.keep 4 (by decide) (by decide)).trans p.sp
  apply ((epilogueAvoid r.pc ptr sp st a b (c.trans ret) low).mono
    fun _ h => ReleaseAll.of h).weaken
  intro t ht
  refine ⟨ht.pc,ht.sp,?_,.last one z.ram rel ht.ram⟩
  intro k hk free
  by_cases bx : k = 3
  · subst k; exact ht.bxSaved
  by_cases bp : k = 5
  · subst k; exact ht.bpSaved
  simp at free
  exact (ht.keep k hk (by simp; omega)).trans
    ((r.keep k hk (by simp; omega)).trans (p.keep k hk (by simp; omega)))

theorem lastReleaseAvoid (h : Prepared x s j y) (one : refs x.ram j = 1) (st : Room s 40)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30)
    (valid : ValidObject (tag x.ram j).toNat (obj x.ram j).toNat)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (keep : ∀ q, U q → UsedAt (putMemory x.ram s x.regs[5] x.regs[3] j) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (lastCost x.ram s x.regs[5] x.regs[3] j + 5) y
      (PutExit x s dest j words) := by
  have arg : memLoad y.ram (fileField j 8) 32 = obj x.ram j := by
    rw [h.ram]
    exact pushed_load st _ _ _ _ 8 (by decide) (by decide)
  have inv' : RamfsInv words y.ram := by
    rw [h.ram]
    exact pushed_inv st inv _ _ _
  rw [putMemory,ite_eq_left one] at keep
  have cert := resolveAvoid (U := U) h.pc h.row h.rcx arg valid h.sp h.bp st.after3 hw inv'
    (by rw [h.ram]; exact fun q hq => (untag_used _ _ q).mp (keep q hq))
  rw [h.ram] at cert
  exact cert.bind fun _ r => lastReturnAvoid one st ret low h r

theorem ofilePutAvoid (live : (openFile x.ram j).refs ≠ 0) (tables : FdTables x.ram)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) (st : Room s 40)
    (low : dest.toNat < 2^30) (pc : x.pc = 0x2021e0) (sp : x.regs[4] = s)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 j.val) (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (putMemory x.ram s x.regs[5] x.regs[3] j) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (putCost x.ram s x.regs[5] x.regs[3] j) x
      (PutExit x s dest j words) := by
  unfold putCost
  apply ((dropRefAvoid pc arg live).mono fun _ h => ReleaseAll.of h).bind
  intro y h
  by_cases one : refs x.ram j = 1
  · rw [ite_eq_left one]
    apply (ReleaseP.ofJournal (U := U)
      (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.prepare h one sp st)).bind
    intro z hz
    exact lastReleaseAvoid hz one st ret low (tables.objects j live) hw inv keep
  · rw [ite_eq_right one]
    apply (ReleaseP.ofJournal (U := U)
      (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.shared
        (st.inode (by decide)) sp ret low h one)).weaken
    rintro z ⟨ip,rsp,kr,ram⟩
    exact ⟨ip,rsp,kr.mono (by intro k hk; simp at hk ⊢; omega),.shared live one ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
