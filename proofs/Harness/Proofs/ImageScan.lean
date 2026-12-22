import Harness.Proofs.ImageSize

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

def BeyondSlot (m : Ram) (src : Fin 16) (i : Nat) : Prop :=
  ∃ j : Fin 16384, i ≤ j.val ∧ j.val < Hybrid.hugePages src ∧
    ¬ inactivePte (imageEntry m src (16384+j.val))

theorem beyondNext
    (clear : inactivePte (imageEntry m src (16384+i))) :
    BeyondSlot m src i ↔ BeyondSlot m src (i+1) := by
  constructor
  · rintro ⟨j,ge,hi,active⟩
    have ne : j.val ≠ i := by intro eq; rw [eq] at active; exact active clear
    exact ⟨j,by omega,hi,active⟩
  · rintro ⟨j,ge,hi,active⟩
    exact ⟨j,by omega,hi,active⟩

theorem hugeCellAddress (src : Fin 16) (lt : i < 16384) :
    c6iMetalLayout.slotPml4 src + (0x23000 : Word) + (num i <<< 3) + 0 = ptCell src (16384+i) := by
  have pt : ptBlock src = c6iMetalLayout.slotPml4 src + 0x3000 := by revert src; decide
  rw [scaledEight lt,ptCell,pt,Nat.mul_add,show num (8*16384+8*i) = num (8*16384)+num (8*i)
    from (BitVec.ofNat_add ..),← BitVec.add_assoc (c6iMetalLayout.slotPml4 src + 0x3000)]
  simp only [BitVec.add_assoc,show ∀ w : Word, w + 0 = w by simp]
  rw [← BitVec.add_assoc (0x3000 : Word)]
  rfl

theorem scanTest (o : Ordinary r) (h : Reached r k root 0x20bbf0)
    (ix : reg (stage r k) 1 = num i)
    (si : reg (stage r k) 6 = c6iMetalLayout.slotPml4 src + 0x23000)
    (lt : i < 16384) (cell : WordCell (M r k) (ptCell src (16384+i))) :
    Retained r k root 0x20bbf4 ∧
    cc (stage r (k+1)) 4 = decide (inactivePte (imageEntry (M r k) src (16384+i))) := by
  have := hugeCellNat src lt
  have := ptNat src
  have rd : Backed (M r k) (ptCell src (16384+i)) 1 :=
    ⟨by omega,by unfold ceiling; omega,fun j hj => cell.live j (by omega)⟩
  obtain ⟨t,z⟩ := testMem8Imm8Step o h (.sib 6 (some 1) 3 .none) (by decide) rfl rfl 1
    b20bbf0 (a := ptCell src (16384+i))
    (by change reg (stage r k) 6 + (reg (stage r k) 1 <<< 3) + 0 = _
        rw [si,ix,hugeCellAddress src lt]) rd
  have byte (a : Word) : memLoad (M r k) a 8 = (memLoad (M r k) a 64).setWidth 8 := by
    rw [BitVec.setWidth_eq_extractLsb' (by decide),
      Refine.extractLsb'_memLoad (M r k) a 0 8 (by decide) (by decide) (by decide)]
    simp
  refine ⟨t,?_⟩
  rw [byte] at z
  exact z

theorem scanLoop (o : Ordinary r) (h : Reached r k root 0x20bbf0)
    (ix : reg (stage r k) 1 = num i)
    (si : reg (stage r k) 6 = c6iMetalLayout.slotPml4 src + 0x23000)
    (limit : reg (stage r k) 14 = num (Hybrid.hugePages src))
    (cells : ∀ j < 16384, WordCell (M r k) (ptCell src (16384+j)))
    (words : ∀ j < 16384, imageEntry (M r k) src (16384+j) = imageEntry m src (16384+j))
    (lt : i < Hybrid.hugePages src) (remaining : i+n = Hybrid.hugePages src) :
    ∃ l, Still r k l ∧ (∀ j, j ≠ 1 → reg (stage r l) j = reg (stage r k) j) ∧
      ((BeyondSlot m src i ∧ Reached r l root 0x20bd81) ∨
       (¬BeyondSlot m src i ∧ Reached r l root 0x20bc02)) := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    have bound := Hybrid.hugePages_le src
    obtain ⟨t,z⟩ := scanTest o h ix si (by omega) (cells i (by omega))
    rw [words i (by omega)] at z
    by_cases clear : inactivePte (imageEntry m src (16384+i))
    · have br := cond32 o t.dest 5 0x187 false
        (by rw [Transfer.ccNotZero,z,decide_eq_true clear]; rfl) b20bbf4 (by decide)
      have inc : Changed r (k+2) root 0x20bbfd 1 (reg (stage r (k+2)) 1 + 1) :=
        inc64Step o br.dest 0x48 0xc1 (by decide) rfl rfl b20bbfa
      have next : reg (stage r (k+3)) 1 = num (i+1) := by
        rw [inc.val,br.regs,t.regs,ix,num_inc]
      obtain ⟨cmp,f⟩ := op20bbfd o inc.dest
      have zf : cc (stage r (k+4)) 5 = decide (i+1 < Hybrid.hugePages src) := by
        rw [Transfer.ccNotZero,Transfer.ccSame f,inc.other 14 (by decide),br.regs,t.regs,limit,next,
          ←decide_not,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,
          ← BitVec.toNat_inj,num_small bound,num_small (by omega)]
        omega
      have jmp := cond8 o cmp.dest 5 0xee _ zf b20bc00 (by decide)
      have d := jmp.dest
      simp only [decide_eq_true_eq] at d
      have st : Still r k (k+5) := (((t.still.trans br.still).trans inc.still).trans cmp.still).trans jmp.still
      have keep (j : BitVec 5) (ne : j ≠ 1) : reg (stage r (k+5)) j = reg (stage r k) j := by
        rw [jmp.regs,cmp.regs,inc.other j ne,br.regs,t.regs]
      rw [beyondNext clear]
      by_cases more : i+1 < Hybrid.hugePages src
      · rw [ite_eq_left more] at d
        have fl : Flow r k (k+5) (fun _ => False) := .plain st
        obtain ⟨l,st',keep',out⟩ := ih d (i := i+1) (by rw [jmp.regs,cmp.regs,next])
          ((keep 6 (by decide)).trans si) ((keep 14 (by decide)).trans limit)
          (fun j hj => (cells j hj).flow fl)
          (fun j hj => ((cells j hj).eq fl (fun _ _ => id)).trans (words j hj)) more (by omega)
        exact ⟨l,st.trans st',fun j ne => (keep' j ne).trans (keep j ne),out⟩
      rw [ite_eq_right more] at d
      refine ⟨_,st,keep,.inr ⟨?_,d⟩⟩
      rintro ⟨j,ge,hi,_⟩
      omega
    · have br := cond32 o t.dest 5 0x187 true
        (by rw [Transfer.ccNotZero,z,decide_eq_false clear]; rfl) b20bbf4 (by decide)
      exact ⟨_,t.still.trans br.still,fun j _ => (br.regs j).trans (t.regs j),
        .inl ⟨⟨⟨i,by omega⟩,Nat.le_refl _,lt,clear⟩,br.dest⟩⟩

theorem imageScan (o : Ordinary r) (h : Reached r k root 0x20bbe4)
    (ix : reg (stage r k) 1 = num (Hybrid.hugePages dst))
    (si : reg (stage r k) 6 = c6iMetalLayout.slotPml4 src + 0x23000)
    (limit : reg (stage r k) 14 = num (Hybrid.hugePages src))
    (imgs : Images (M r k) dst src) :
    ∃ l, Still r k l ∧ (∀ j, j ≠ 1 → reg (stage r l) j = reg (stage r k) j) ∧
      ((BeyondSlot (M r k) src (Hybrid.hugePages dst) ∧ Reached r l root 0x20bd81) ∨
       (¬BeyondSlot (M r k) src (Hybrid.hugePages dst) ∧ Reached r l root 0x20bc02)) := by
  obtain ⟨t,f⟩ := op20bbe4 o h
  have ge : cc (stage r (k+1)) 3 = decide (Hybrid.hugePages src ≤ Hybrid.hugePages dst) := by
    rw [Transfer.ccAtLeast f,ix,limit,num_small (Hybrid.hugePages_le src),
      num_small (Hybrid.hugePages_le dst)]
  by_cases fits : Hybrid.hugePages src ≤ Hybrid.hugePages dst
  · have j := cond8 o t.dest 3 0x19 true (ge.trans (decide_eq_true fits)) b20bbe7 (by decide)
    refine ⟨_,t.still.trans j.still,fun a _ => (j.regs a).trans (t.regs a),.inr ⟨?_,j.dest⟩⟩
    rintro ⟨a,bd,lt,_⟩
    omega
  have j := cond8 o t.dest 3 0x19 false (ge.trans (decide_eq_false fits)) b20bbe7 (by decide)
  have pad := op20bbe9 o j.dest
  have st := (t.still.trans j.still).trans pad.still
  have regs (a : BitVec 5) := (pad.regs a).trans ((j.regs a).trans (t.regs a))
  have fl : Flow r k (k+3) (fun _ => False) := .plain st
  obtain ⟨l,st',keep,out⟩ := scanLoop (m := M r k) (n := Hybrid.hugePages src - Hybrid.hugePages dst)
    o pad.dest ((regs 1).trans ix) ((regs 6).trans si) ((regs 14).trans limit)
    (fun a ha => (imgs.hugeSource a ha).flow fl)
    (fun a ha => (imgs.hugeSource a ha).eq fl (fun _ _ => id)) (by omega) (by omega)
  exact ⟨l,st.trans st',fun a ne => (keep a ne).trans (regs a),out⟩

end Channel
end JobChannel.HTTPS.Agent.Low
