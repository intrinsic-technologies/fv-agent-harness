import Kernel.Proofs.ProcessOutExecTrace
import Kernel.Proofs.FamilyExecSlotSweepPlan
import Kernel.Proofs.FamilyExecSlotImagePlan

namespace Kernel.Proofs.Direct.ProcessOutside.Exec.Stack
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC
open SlotModel.FsRecovery.Close
open Release (Stable Protect)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i : Fin 16} {s dest : Addr} {words : Nat} {U : Fin 4 → Prop}

def kept (p : Addr) : Prop := ReapJournal.kept p ∨ Window 0x222ae0 0x206800 p
abbrev Cert := Avoid.OtherCert kept

theorem input (p : Addr) (hp : kept p) : Inputs p :=
  hp.elim (NetRun.DenialVisit.Widen.input (fun _ => Journal.kept_input) p)
    ProcessFiles.inodeInput

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := by
  have old := ReapJournal.above (v := v) lo hi
  have inode : Avoids (Window 0x222ae0 0x206800) (Write.store a v).journal := by
    refine .store old.1 ?_ (by omega)
    intro p hp inside
    unfold Window at hp inside
    omega
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (inode.2 p b mem)⟩

leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.Exec.Stack SlotModel.FsRecovery.Close.finish
leaf_journal_at Kernel.Proofs.Direct.ProcessOutside.Exec.Stack
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.callSweep
leaf_journal_at Kernel.Proofs.Direct.ProcessOutside.Exec.Stack
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.callImage

theorem enter (pc : x.pc = startPc true) (arg : x.regs[7] = proc lm i)
    (sp : x.regs[4] = s) (st : Room s 72) :
    Avoid.Bare kept 1 x (fun a => Cert 6 a (Entered x true i s)) := by
  have t := Room.next (n := 64) st
  have u := Room.next (n := 56) t
  have th : (s - 8#64).toNat + 8 = s.toNat ∧ (s - 8#64 - 8#64).toNat + 16 = s.toNat ∧
      (s - 8#64 - 8#64 - 8#64).toNat + 24 = s.toNat := st.three (by decide)
  have bounds := st
  unfold Room at bounds
  apply AvoidCert.atPc (pc := 0x202310) pc
  slot_avoid_step (⟨ip202310,unchanged⟩ : Mx.Fixed _ _) with [sp]
  · exact st.save (by decide)
  · exact above (by omega) (by omega)
  apply AvoidCert.done
  slot_avoid_step (Avoid.markOther _ _ ip202311 rfl unchanged rfl) with [sp]
  slot_avoid_step (Avoid.markOther _ _ ip202314 rfl unchanged rfl) with [sp]
  · exact t.save (by decide)
  · exact above (by omega) (by omega)
  slot_avoid_step (Avoid.markOther _ _ ip202316 rfl unchanged rfl) with [sp]
  · exact u.save (by decide)
  · exact above (by omega) (by omega)
  slot_avoid_step (Avoid.markOther _ _ ip202317 rfl unchanged rfl) with []
  slot_avoid_step (Avoid.markOther _ _ ip20231a rfl unchanged rfl) with [Direct.PrepCert.Form.xor32X]
  refine AvoidCert.jump (Avoid.markOther _ _ ip20231d rfl unchanged rfl)
    0x202329 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp [arg]
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

private theorem past {P : Addr → Prop} {Q : View → Prop} {k : Nat} {m : Ram}
    (h : Avoid.Bare P k x Q) (fr : Frame P m x.ram) :
    Avoid.Bare P k x (fun y => Q y ∧ Frame P m y.ram) := by
  induction h with
  | done q => exact .done ⟨q,fr⟩
  | issue site pc guard safe _ ih =>
    exact .issue site pc guard safe fun q =>
      ih q (fr.trans (SlotModel.SysTransition.journalFrame _ (safe q).2))

private theorem subset {m : Ram} (p : Addr) (h : Protect (Reap.ReleaseP U) m p) :
    kept p := by
  rcases h with (rel|pas) | stable
  · exact .inl (.inl (ReleaseP.kept rel))
  · exact .inl (.inr pas)
  exact .inr stable.area

theorem tailRows {a : View} (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (st : Room s 72) (low : dest.toNat < 2^30) (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (output x true s i) q)
    (tail : Cert 6 a (Entered x true i s)) :
    ProcessRings.Release.OtherCode (Reap.ReleaseP U) (afterExecPush x s i) a
      (Exit x true s dest i words) := by
  unfold afterExecPush
  apply (Reap.Live.ofJournal (U := U) (tail.mono fun _ hp => .inl hp)).bind
  intro y h
  have valid : Valid words y.ram := by rw [h.ram]; exact v.save st _ _ _
  have run := Reap.Live.sweepExec (U := U) (words := words) valid hw h.sp st.loop h.bp h.pc h.ptr h.idx
    (by rw [h.ram]; exact keep) 32 (by decide)
  rw [h.ram] at run
  exact run.bind fun _ step => Reap.Live.ofJournal (U := U)
    (ReapJournal.Checked.SlotModel.FsRecovery.Close.finish st ret low h step)

theorem split (sweep : Release.ExecSweep) (put : InodePut)
    (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 72)
    (low : dest.toNat < 2^30) (pc : x.pc = startPc true)
    (sp : x.regs[4] = s) (arg : x.regs[7] = proc lm i) (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (output x true s i) q) :
    Avoid.Bare (Protect (Reap.ReleaseP (fun _ => True)) x.ram) 1 x
      (fun a => Avoid.OtherCert (Protect (Reap.ReleaseP U) x.ram)
        (afterExecPush x s i) a (Exit x true s dest i words) ∧
        ProcessRings.Release.OtherCode (Reap.ReleaseP U) (afterExecPush x s i) a
          (Exit x true s dest i words)) := by
  apply ((past (enter pc arg sp st) (.refl _)).mono (subset (U := fun _ => True))).weaken
  rintro a ⟨tail,fr⟩
  refine ⟨?_,tailRows v hw st low ret keep tail⟩
  have post : Release.Cert (Reap.ReleaseP U) Avoid.OtherSite
      (afterExecPush x s i) a (Exit x true s dest i words) := by
    unfold afterExecPush
    have first : Release.Cert (Reap.ReleaseP U) Avoid.OtherSite 6 a (Entered x true i s) :=
      fun _ => tail.mono subset
    apply first.bind
    intro y h
    have valid : Valid words y.ram := by rw [h.ram]; exact v.save st _ _ _
    have run := sweep (U := U) (words := words) valid hw h.sp st.loop h.bp h.pc h.ptr h.idx
      (by rw [h.ram]; exact keep) 32 (by decide)
    rw [h.ram] at run
    exact run.bind fun _ step _ =>
      (Checked.SlotModel.FsRecovery.Close.finish st ret low h step).mono subset
  apply (post put).mono
  rintro p (hp|hp)
  · exact .inl hp
  exact .inr (hp.next (fr.mono fun _ h => .inr h.area))

end Kernel.Proofs.Direct.ProcessOutside.Exec.Stack
