import Kernel.Proofs.ProcessFilePoolDrop
import Kernel.Proofs.ProcessFilePoolResolve

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {x y : View} {words : Nat} {s dest : Addr} {j : Fin 128} {U : Fin 4 → Prop}

theorem epilogue {bp bx : Addr} (empty : (openFile x.ram j).refs = 0)
    (pc : x.pc = 0x2022ad) (ptr : x.regs[3] = fileField j 4)
    (sp : x.regs[4] = s-8-8-8) (st : Room s 40)
    (bpWord : memLoad x.ram (s-8) 64 = bp) (bxWord : memLoad x.ram (s-8-8) 64 = bx)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30) :
    Tracked Reap.ReleaseAll OtherSite 5 x (Returned x s dest bp bx j) := by
  have slots := st.three (by decide)
  have head := Tracked.one (Reap.clearKindAvoid pc ptr) (fun z out => by
    rw [out.2.2]
    exact ReleaseStep.clearKind empty)
  refine head.bind (k := 4) ?_
  rintro y ⟨ip,regs,ram⟩
  have back (p : Addr) (l : 0x1220000 ≤ p.toNat) (b : p.toNat + 8 ≤ 0x1240000) :
      memLoad y.ram p 64 = memLoad x.ram p 64 := by
    rw [ram]; exact untag_load _ _ l b
  have room := st
  unfold Room at room
  apply (Tracked.journal (U := fun _ => True)
    (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.pop ip
    (by rw [regs]; exact sp) st
    ((back (s-8) (by omega) (by omega)).trans bpWord)
    ((back (s-8-8) (by omega) (by omega)).trans bxWord)
    ((back s (by omega) (by omega)).trans ret) low)).weaken
  intro z hz
  exact ⟨hz.pc,hz.sp,hz.bpSaved,hz.bxSaved,by rw [← regs]; exact hz.keep,hz.ram.trans ram⟩

theorem lastReturn {z : View} (one : refs x.ram j = 1) (st : Room s 40)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30)
    (p : Prepared x s j y)
    (r : Resolved y (s-8-8-8) (s-8) (tag x.ram j) (obj x.ram j) words z) :
    Tracked (Reap.ReleaseP U) OtherSite 5 z (PutExit x s dest j words) := by
  have rel : LastEffect x.ram s x.regs[5] x.regs[3] j words z.ram := by
    have h := r.effect
    rw [p.ram] at h
    exact h
  obtain ⟨a,b,c⟩ := released_words st rel
  have ptr := (r.keep 3 (by decide) (by decide)).trans p.ptr
  have sp := (r.keep 4 (by decide) (by decide)).trans p.sp
  have empty : (openFile z.ram j).refs = 0 := by
    change (memLoad z.ram (fileField j 0) 32).toNat = 0
    rw [last_count st rel,one]
    decide
  apply ((epilogue empty r.pc ptr sp st a b (c.trans ret) low).mono
    fun _ h => Reap.ReleaseAll.of h).weaken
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

theorem lastRelease (h : Prepared x s j y) (one : refs x.ram j = 1) (st : Room s 40)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30)
    (valid : ValidObject (tag x.ram j).toNat (obj x.ram j).toNat)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (keep : ∀ q, U q → UsedAt (putMemory x.ram s x.regs[5] x.regs[3] j) q) :
    Tracked (Reap.ReleaseP U) OtherSite (lastCost x.ram s x.regs[5] x.regs[3] j + 5) y
      (PutExit x s dest j words) := by
  have arg : memLoad y.ram (fileField j 8) 32 = obj x.ram j := by
    rw [h.ram]
    exact pushed_load st _ _ _ _ 8 (by decide) (by decide)
  have inv' : RamfsInv words y.ram := by
    rw [h.ram]
    exact pushed_inv st inv _ _ _
  rw [putMemory,ite_eq_left one] at keep
  have cert := Kernel.Proofs.PoolResolve.Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.resolveAvoid
    (U := U) h.pc h.row h.rcx arg valid h.sp h.bp st.after3 hw inv'
    (by rw [h.ram]; exact fun q hq => (untag_used _ _ q).mp (keep q hq))
  rw [h.ram] at cert
  exact (Tracked.withHeaders cert).bind fun _ r => lastReturn one st ret low h r

theorem ofilePut (live : (openFile x.ram j).refs ≠ 0) (tables : FdTables x.ram)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) (st : Room s 40)
    (low : dest.toNat < 2^30) (pc : x.pc = 0x2021e0) (sp : x.regs[4] = s)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 j.val) (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (putMemory x.ram s x.regs[5] x.regs[3] j) q) :
    Tracked (Reap.ReleaseP U) OtherSite (putCost x.ram s x.regs[5] x.regs[3] j) x
      (PutExit x s dest j words) := by
  unfold putCost
  apply ((dropRef pc arg live).mono fun _ h => Reap.ReleaseAll.of h).bind
  intro y h
  by_cases one : refs x.ram j = 1
  · rw [ite_eq_left one]
    apply (Tracked.journal (U := U)
      (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.prepare h one sp st)).bind
    intro z hz
    exact lastRelease hz one st ret low (tables.objects j live) hw inv keep
  · rw [ite_eq_right one]
    apply (Tracked.journal (U := U)
      (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.shared
        (st.inode (by decide)) sp ret low h one)).weaken
    rintro z ⟨ip,rsp,kr,ram⟩
    exact ⟨ip,rsp,kr.mono (by intro k hk; simp at hk ⊢; omega),.shared live one ram⟩

end Kernel.Proofs.Direct.ProcessFilePool
