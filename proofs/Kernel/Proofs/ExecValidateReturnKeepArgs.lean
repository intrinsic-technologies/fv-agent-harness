import Kernel.Proofs.FamilyExecPreHandoff

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem strOffset_succ (ss : List (List UInt8)) (n : Nat) (s : List UInt8)
    (h : ss[n]? = some s) : strOffset ss (n+1) = strOffset ss n + (s.length + 1) := by
  unfold strOffset
  rw [List.take_add_one,h]
  simp

theorem strOffset_mono (ss : List (List UInt8)) {a b : Nat} (h : a ≤ b) :
    strOffset ss a ≤ strOffset ss b := by
  unfold strOffset
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add]
  simp [List.map_append,List.sum_append]

theorem strOffset_end (ss : List (List UInt8)) (n : Nat) (s : List UInt8)
    (h : ss[n]? = some s) : strOffset ss n + s.length + 1 ≤ strOffset ss ss.length := by
  have hn : n < ss.length := (List.getElem?_eq_some_iff.mp h).1
  have := strOffset_mono ss (a := n+1) (b := ss.length) (by omega)
  rw [strOffset_succ ss n s h] at this
  omega

theorem ExecArgs.frame {m m' : Ram} {P : Addr → Prop}
    (hk : ∀ p, Window 0x210b10 0x1110 p → P p) (fr : Frame P m m') (h : ExecArgs m) :
    ExecArgs m' := by
  obtain ⟨argv,envp,v⟩ := h
  have ld : ∀ (a : Addr) (n : Nat), 0x210b10 ≤ a.toNat → a.toNat + n/8 ≤ 0x211c20 →
      memLoad m' a n = memLoad m a n :=
    fun a n lo hi => fr.load ⟨by omega,by omega,fun p l u => hk p ⟨by omega,by omega⟩⟩
  have pk : ∀ k : Nat, k ≤ 0x1000 → peek m' (0x210b20 + BitVec.ofNat 64 k) =
      peek m (0x210b20 + BitVec.ofNat 64 k) := by
    intro k hk'
    apply fr
    apply hk
    have e : (0x210b20 : Addr).toNat = 0x210b20 := by decide
    have := addr_sum (0x210b20 : Addr) k (by rw [e]; omega)
    unfold Window
    rw [this,e]
    omega
  have small := v.small
  have fits := v.fits
  refine ⟨argv,envp,⟨?_,?_,?_,small,fits,?_⟩⟩
  · rw [ld _ 32 (by decide) (by decide)]; exact v.argc
  · rw [ld _ 32 (by decide) (by decide)]; exact v.envc
  · rw [ld _ 64 (by decide) (by decide)]; exact v.len
  · intro n s hs
    obtain ⟨off,bytes,nul⟩ := v.strings n s hs
    have hend := strOffset_end _ n s hs
    have hn : n < (argv ++ envp).length := (List.getElem?_eq_some_iff.mp hs).1
    have hlen : (argv ++ envp).length ≤ 32 := by simp; omega
    refine ⟨?_,fun j c hc => ?_,?_⟩
    · have e : ((0x211b20 : Addr) + BitVec.ofNat 64 (8*n)).toNat = 0x211b20 + 8*n := by
        have e0 : (0x211b20 : Addr).toNat = 0x211b20 := by decide
        rw [addr_sum _ _ (by rw [e0]; omega),e0]
      rw [ld _ 64 (by rw [e]; omega) (by rw [e]; omega)]
      exact off
    · obtain ⟨nz,pc⟩ := bytes j c hc
      have hj : j < s.length := (List.getElem?_eq_some_iff.mp hc).1
      exact ⟨nz,by rw [pk _ (by omega)]; exact pc⟩
    · rw [pk _ (by omega)]
      exact nul

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
