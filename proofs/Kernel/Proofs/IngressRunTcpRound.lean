import Kernel.Proofs.IngressRunTcpStart

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {pc next : Addr}
  {id off n i : Nat} {f : ByteArray} {acc v : Word}

theorem Walk.add (s : Walk D x id off f n pc i acc y) (a : Added y next v z) :
    Walk D x id off f n next i v z := by
  refine ⟨a.ip,⟨?_,?_,?_,?_,?_⟩,?_,?_,a.acc,s.keep.trans (a.keep.mono (by simp)),a.ram.trans s.ram⟩
  · rw [a.ram]; exact s.input.src
  · rw [a.ram]; exact s.input.pay
  · rw [a.keep 6 (by decide) (by decide),s.input.data]
  · rw [a.keep 11 (by decide) (by decide),s.input.cursor]
  · rw [a.keep 9 (by decide) (by decide),s.input.finish]
  · rw [a.keep 7 (by decide) (by decide),s.limit]
  · rw [a.keep 2 (by decide) (by decide),s.length]

theorem Walk.inc (s : Walk D x id off f n 0x207770 i acc y) (a : Advanced y i z) :
    Walk D x id off f n 0x207737 (i+2) acc z := by
  refine ⟨a.ip,⟨?_,?_,?_,a.cursor,?_⟩,?_,?_,?_,s.keep.trans (a.keep.mono (by simp)),a.ram.trans s.ram⟩
  · rw [a.ram]; exact s.input.src
  · rw [a.ram]; exact s.input.pay
  · rw [a.keep 6 (by decide) (by decide),s.input.data]
  · rw [a.keep 9 (by decide) (by decide),s.input.finish]
  · rw [a.keep 7 (by decide) (by decide),s.limit]
  · rw [a.keep 2 (by decide) (by decide),s.length]
  · rw [a.keep 10 (by decide) (by decide),s.sum]

def roundPCs : List Addr :=
  [0x207737,0x20773a] ++ ((highPCs ++ lowPCs) ++ [0x207770,0x207774])

def tailPCs : List Addr := [0x207737,0x20773a,0x207776,0x207779]

theorem Walk.pair (s : Walk D x id off f n 0x207737 i acc y)
    (hi : i+2 ≤ f.size) (bound : f.size ≤ 1514) :
    Leaf D roundPCs y (Walk D x id off f n 0x207737 (i+2)
      (acc + (maskedByte f n i 0 <<< 8) + maskedByte f n i 1)) := by
  have branch := pairTest D s.ip s.input.cursor s.limit (by omega) bound
  rw [ite_eq_right (by omega)] at branch
  refine branch.bind (qs := (highPCs ++ lowPCs) ++ [0x207770,0x207774]) fun _ a => ?_
  have h := s.jump a
  refine (h.input.pair h.ip (by omega)).bind (qs := [0x207770,0x207774]) fun _ b => ?_
  rw [h.sum] at b
  have j := h.add b
  exact (advancePair D j.ip j.input.cursor (by omega)).weaken fun _ step => j.inc step

theorem Walk.lastTest (s : Walk D x id off f n 0x207737 i acc y)
    (hi : i ≤ f.size) (last : f.size ≤ i+1) (bound : f.size ≤ 1514) :
    Leaf D tailPCs y (Walk D x id off f n (if f.size ≤ i then 0x207794 else 0x20777b) i acc) := by
  have branch := pairTest D s.ip s.input.cursor s.limit hi bound
  rw [ite_eq_left (by omega)] at branch
  refine branch.bind (qs := [0x207776,0x207779]) fun _ a => ?_
  have h := s.jump a
  exact (oddTest D h.ip h.input.cursor h.length hi bound).weaken fun _ step => h.jump step

theorem Walk.lastByte (s : Walk D x id off f n 0x207737 i acc y)
    (last : i+1 = f.size) (bound : f.size ≤ 1514) :
    Leaf D (tailPCs ++ oddPCs) y
      (Walk D x id off f n 0x207794 i (acc + (maskedByte f n i 0 <<< 8))) := by
  have branch := s.lastTest (by omega) (by omega) bound
  rw [ite_eq_right (by omega)] at branch
  refine branch.bind (qs := oddPCs) fun _ h => ?_
  refine (h.input.odd h.ip (by omega)).weaken fun _ b => ?_
  rw [h.sum] at b
  exact h.add b

end Kernel.Proofs.Direct.IngressFilter
