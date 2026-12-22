import Harness.Proofs.HighTextProtectedActive
import Harness.Proofs.HighTextEat
import Harness.Proofs.HighTextFieldSites

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Transport (CertWalk ProtectedWalk SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {allow : Bool} {r : Option Bytes} {ch : UInt8}

theorem protectedEat [StackModel σ] [Separate σ] : ProtectedEatContract σ := by
  intro s p xs pat site args safe away
  obtain ⟨t,done,_,held⟩ := Eat.Checked.eat_ret site args safe
  exact ⟨t,done,held away⟩

structure Run (s t : X86.State σ) (pc stop n k : Nat) (allow : Bool) (xs : Bytes) : Prop
    extends ProtectedActive code s t pc where
  regs : Regs s t n k allow
  rem : Remaining t.external (gpr s 7) stop xs

theorem Run.move (h : Run s t pc stop n k allow xs) (p : PrivateCursor code t u i)
    (eq : ∀ j ∈ Ulib.libFixed, gpr u j = gpr t j) (bp : gpr u 5 = gpr t 5) :
    Run s u i stop n k allow xs := by
  refine ⟨h.toProtectedActive.move p (eq 4 (by decide)),h.regs.keep ?_,p.mem.symm ▸ h.rem⟩
  intro j hj
  have incl : ∀ j ∈ preserved, j = 5 ∨ j ∈ Ulib.libFixed := by decide
  rcases incl j hj with rfl|mem
  · exact bp
  · exact eq j mem

theorem Run.same (h : Run s t pc stop n k allow xs) (p : PrivateCursor code t u i)
    (g : gpr u = gpr t) : Run s u i stop n k allow xs :=
  h.move p (fun _ _ => by rw [g]) (by rw [g])

theorem Run.literal (h : Run s t pc stop n k allow xs) [StackModel σ] [Separate σ]
    {pat : Bytes} {off : Nat} (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x2a1a (pcAt j))
    (loc : gpr t 7 = gpr s 7) (raw : RoSlice off pat)
    (ptr : gpr t 6 = pcAt off) (len : dword t 2 = word32 pat.length)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, Run s u j stop n k allow ((eat xs pat).getD xs) ∧
      gpr u 0 = Eat.verdict (eat xs pat) := by
  obtain ⟨x,v,bound⟩ := h.rem
  obtain ⟨u,res⟩ := h.toProtectedActive.literal protectedEat found target invoke v loc raw ptr len safe away
  exact ⟨u,⟨res.point,h.regs.keep res.kept,res.remaining bound v⟩,res.value⟩

variable [StackModel σ]

theorem finish (h : ProtectedActive code s t 0x2bb5) (reg : gpr t 14 = Eat.verdict r)
    (out : ReturnedView t.external (gpr s 7) stop r) : BothResult s stop r := by
  obtain ⟨a,pa,ga⟩ := step2bb5 (PrivateCursor.start h.toSite)
  obtain ⟨u,pu,gu⟩ := step2bb8 pa
  have exit := h.exit (x := Eat.verdict r) pu (by rw [gu,ga]; rfl)
    (by rw [gu,ga,dword,reg]; cases r <;> rfl)
  obtain ⟨z,back,mem,walk,held⟩ := restoreFrame exit
  exact h.resultBoth back mem out walk held

theorem fail (h : ProtectedActive code s t 0x2bb5) (z : gpr t 14 = 0) : BothResult s stop none :=
  finish h z (fun _ bad => by contradiction)

theorem Run.fail (h : Run s t 0x2bb5 stop n k allow xs) : BothResult s stop none :=
  Field.Checked.fail h.toProtectedActive h.regs.zero

theorem closed (h : Run s t 0x2bab stop n k allow xs) :
    BothResult s stop (if allow = true ∨ k ≠ 0 then some xs else none) := by
  obtain ⟨a,pa,ga⟩ := step2bab (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb,fb⟩ := step2bae pa
  obtain ⟨u,pu,gu⟩ := step2bb1 pb
  have next := h.toProtectedActive.move pu (by rw [gu,gb,ga]; rfl)
  have z : gpr b 14 = 0 := by rw [gb,ga,BitVec.xor_self]; rfl
  have used : dword a 13 = word32 k := by rw [dword,ga]; exact h.regs.used
  have flag : dword a 3 ≠ 0 ↔ allow = true := by rw [dword,ga]; exact h.regs.flag
  have nz : (word32 k ||| dword a 3) ≠ 0 ↔ allow = true ∨ k ≠ 0 := by
    have small := h.regs.small
    have iff : word32 k = 0 ↔ k = 0 := by
      rw [← BitVec.toNat_inj,natWord32 (by omega)]; rfl
    change ¬ (word32 k ||| dword a 3) = 0#32 ↔ _
    rw [BitVec.or_eq_zero_iff,← flag]
    have iff' : word32 k = 0#32 ↔ k = 0 := iff
    rw [iff']
    constructor
    · intro no
      by_cases z : k = 0
      · exact .inl (fun e => no ⟨z,e⟩)
      exact .inr z
    · rintro (no|no) ⟨q,e⟩
      · exact no e
      · exact no q
  rw [fb,used] at gu
  split
  · rename_i pos
    rw [beq_eq_false_iff_ne.mpr (nz.mpr pos),z] at gu
    apply finish next (by rw [gu]; change mergeGPR 8 1 0 = 1; decide +kernel)
    intro ys eq
    cases eq
    exact pu.mem.symm ▸ h.rem
  · rename_i neg
    rw [Decidable.byContradiction (mt nz.mp neg),beq_self_eq_true,z] at gu
    exact fail next (by rw [gu]; change mergeGPR 8 0 0 = 0; decide +kernel)

def Restart (s : X86.State σ) (stop n k : Nat) (allow : Bool) (xs : Bytes) :=
  if xs = [] then BothResult s stop none else
  ∃ t, Run s t 0x2aa0 stop n k allow xs ∧ dword t 0 = word32 xs.length

theorem fromCount (h : Run s t 0x2b0d stop n k allow xs)
    (len : dword t 0 = word32 xs.length) : Restart s stop n k allow xs := by
  obtain ⟨a,pa,ga,fa⟩ := step2b0d (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2b0f pa
  rw [fa,len] at pb
  unfold Restart
  split
  · rename_i nil
    subst xs
    obtain ⟨u,pu,gu⟩ := step2b11 pb
    exact (h.same pu (gu.trans (gb.trans ga))).fail
  · rename_i ne
    obtain ⟨_,v,_⟩ := h.rem
    rw [Controller.UTF8.nonzero (List.length_pos_iff.mpr ne) v.small] at pb
    exact ⟨b,h.same pb (gb.trans ga),by rw [dword,gb,ga]; exact len⟩

theorem restart (h : Run s t 0x2b08 stop n k allow xs) : Restart s stop n k allow xs := by
  obtain ⟨_,v,_⟩ := h.rem
  obtain ⟨a,pa,ga⟩ := step2b08 (PrivateCursor.start h.toSite)
    (by rw [h.regs.cur]; exact h.saved.live.read (.inl v.count))
  have step := h.move pa (by
    intro j hj
    have nz := (show ∀ i ∈ Ulib.libFixed, i ≠ 0 by decide) j hj
    rw [ga,setReg,ite_eq_right nz]) (by rw [ga]; rfl)
  apply fromCount step
  rw [dword,ga,h.regs.cur,v.len]
  exact low32 _

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
