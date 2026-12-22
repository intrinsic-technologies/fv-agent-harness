import Kernel.Proofs.UserImageRunHugeBegin
import Kernel.Proofs.UserImageRunHugeCall

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram}

theorem LargeLoop.tail (hi : i < 16384) (r : LargeRegs s d i y) (pc : y.pc = 0x20bcf0)
    (w : LargeWords s d m) (p : Progress s d x m (16384+i+1) y.ram) :
    Cert 4 y (LargeLoop s d x (i+1)) := by
  refine (r.tail hi pc).weaken fun z post => ⟨post.2.1,post.1,m,w,?_⟩
  rw [post.2.2]
  exact p

def holeCost (s : Fin 16) (i : Nat) := if i < hugePages s then 10 else 7

theorem LargeLoop.hole (h : LargeLoop s d x i y) (ne : s ≠ d) (hi : i < 16384)
    (zero : WordAt x.ram (flat s 35 i) 0) :
    Cert (holeCost s i) y (LargeLoop s d x (i+1)) := by
  let l : LeafPos := ⟨true,i,hi⟩
  have pc : y.pc = 0x20bd03 := h.pc.trans (by simp [largePc,Nat.ne_of_lt hi])
  obtain ⟨m,words,p⟩ := h.current
  have ok := Progress.hole (l := l) p zero
  by_cases hs : i < hugePages s
  · rw [holeCost,ite_eq_left hs]
    refine (h.toLargeRegs.guard hi pc).bind (m := 7) ?_
    rintro z ⟨ip,regs,ram⟩
    rw [ite_eq_left hs] at ip
    have checked : Progress s d x m (l.rank+1) z.ram := by rw [ram]; exact ok
    have w := checked.read ne l zero
    refine (regs.test hs ip w 0x20bcf0 (fun _ => rfl)).bind (m := 4) ?_
    rintro t ⟨ip',regs',_,mem⟩
    apply LargeLoop.tail hi regs' ip' words
    rw [mem]
    exact checked
  · rw [holeCost,ite_eq_right hs]
    refine (h.toLargeRegs.guard hi pc).bind (m := 4) ?_
    rintro z ⟨ip,regs,ram⟩
    rw [ite_eq_right hs] at ip
    apply LargeLoop.tail hi regs ip words
    rw [ram]
    exact ok

def presentCost := 3 + (3 + (hugeCost + 4))

theorem LargeLoop.mapped (h : LargeLoop s d x i y) (ne : s ≠ d)
    (hs : i < hugePages s) (hd : i < hugePages d) (parent : SlotBacked x.ram s)
    (word : WordAt x.ram (flat s 35 i) (large s i ||| 0xe7#64)) :
    Track (fun _ => False) (journal d) presentCost y (LargeLoop s d x (i+1)) := by
  have hi := Nat.lt_of_lt_of_le hs (hugePages_bound s)
  let l : LeafPos := ⟨true,i,hi⟩
  have pc : y.pc = 0x20bd03 := h.pc.trans (by simp [largePc,Nat.ne_of_lt hi])
  obtain ⟨m,words,p⟩ := h.current
  refine (Track.ofDirect (h.toLargeRegs.guard hi pc)).bind (k := 3 + (hugeCost + 4)) ?_
  rintro z ⟨ip,regs,ram⟩
  rw [ite_eq_left hs] at ip
  have cleared : Progress s d x m l.rank z.ram := by
    rw [ram]
    exact Progress.clear (l := l) p
  have w := cleared.read ne l word
  have test := regs.test hs ip w 0x20bd1a
    (fun af => ite_eq_right (by rw [large_set]; decide))
  refine (Track.ofDirect test).bind (k := hugeCost + 4) ?_
  rintro q ⟨pc',regs',arg,mem⟩
  have cur : Progress s d x m l.rank q.ram := by rw [mem]; exact cleared
  refine (regs'.copy hs hd pc' arg (words.frame cur.stack) ne
    (parent.frame (cur.source ne)) cur.backed).bind (k := 4) ?_
  rintro t ⟨ip',after,r,copy,store⟩
  apply Track.ofDirect
  apply LargeLoop.tail hi after ip' words
  rw [store]
  exact Progress.install (l := l) cur ne (large_slice s hs) (large_slice d hd)
    parent word copy (fun tree => large_install tree hd)

theorem large_loop (tree : UserState.Tree m s) (ne : s ≠ d)
    (parent : SlotBacked m s) (fit : Fits m s d)
    (left : Nat) (count : i+left = 16384) :
    ∃ n, ∀ x y : View, x.ram = m → LargeLoop s d x i y →
      Track (fun _ => False) (journal d) n y (LargeLoop s d x 16384) := by
  induction left generalizing i with
  | zero =>
    have eq : i = 16384 := by omega
    subst i
    exact ⟨0,fun _ _ _ q => .done q⟩
  | succ k ih =>
    have hi : i < 16384 := by omega
    obtain ⟨n,next⟩ := ih (i := i+1) (by omega)
    rcases large_leaf tree hi with zero | ⟨hs,word⟩
    · exact ⟨holeCost s i+n,fun x _ eq a =>
        (Track.ofDirect (a.hole ne hi (eq.symm ▸ zero))).bind fun z => next x z eq⟩
    · have hd := fit.dest hs word
      exact ⟨presentCost+n,fun x _ eq a =>
        (a.mapped ne hs hd (eq.symm ▸ parent) (eq.symm ▸ word)).bind fun z => next x z eq⟩

end Kernel.Proofs.Direct.UserImage
