import Kernel.Proofs.ProcRecoveryLoadMapLoop
import Kernel.Proofs.ProcRecoveryLoadSelect
import Kernel.Proofs.UserMapRunTranslate

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def OldBytes (i : Fin 16) (m t : Ram) :=
  ∀ va : Addr, Small va → Mapped m i va →
    peek t (physical i va) = peek m (physical i va)

variable {i : Fin 16} {s src info page stop size : Addr} {x y z u : View} {m t : Ram}
  {w : InitialWorld} {D : Addr → Prop} {j : Nat}

theorem MapCall.oldBytes (c : MapCall i s page stop y z) (h : Caller i s src info x)
    (v : Page page stop) (post : MapPost i page (s-120) 0x20634b z u) :
    OldBytes i y.ram u.ram := by
  intro va sm mapped
  have high := physical_high i sm
  have bound : s.toNat + 16 ≤ 0x123fff8 := by
    have := h.stack
    have := h.dest
    have := h.high
    omega
  have pos : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have bot := c.call.bottom_nat
  have skip : ¬ Window (bottom (s-120)).toNat 56 (physical i va) := by
    unfold Window
    omega
  have initial : peek z.ram (physical i va) = peek y.ram (physical i va) := by
    rw [c.mem]
    exact h.pushFrame _ _ _ (by unfold Window; omega)
  refine Eq.trans ?_ initial
  by_cases eq : va.toNat / 4096 = page.toNat / 4096
  · have pages := (c.tables h).mono (fun p (k : SlotInit.pages i p) =>
      Or.inl (UserState.pages_area i p k))
    have found : Mapped z.ram i page := (mapped.frame sm pages).same_page eq
    exact post.existing found.present _ skip
  · apply post.frame
    refine ⟨skip,?_,?_,?_⟩
    · rw [Window,physical_nat i sm,v.small.frame_nat i]
      unfold Small at sm
      have := v.low
      omega
    · have := (v.small.pte_write i).1
      unfold Window
      omega
    · have := count_nat i
      unfold Window
      omega

theorem mapRoundKeep (hw : valid w) (h : Caller i s src info x)
    (a : MapAt i s 0x206340 page stop y) (p : Page page stop)
    (space : Space i y.ram) (fr : Frame UserState.Protected m y.ram) :
    HighCert.PublicTrack w D (journal i) (roundCost m i page) y
      (fun t => Round i s page stop m y t ∧ OldBytes i y.ram t.ram) := by
  unfold roundCost
  refine (HighCert.PublicTrack.ofDirect (mapCall h a p space)).bind fun z c => ?_
  have run := HighCert.PublicTrack.map_page (D := D) (J := journal i) hw c.call
    (fun _ => p.log i)
  rw [p.cost (fr.trans (c.tables h)) i] at run
  refine run.bind fun u post => ?_
  refine HighCert.PublicTrack.ofDirect ((mapTail c post).weaken ?_)
  rintro t ⟨next,mem⟩
  refine ⟨⟨next,?_,?_⟩,?_⟩
  · rw [mem]; exact c.change h p fr post
  · rw [mem]; exact post.mapped
  · rw [mem]; exact c.oldBytes h p post

theorem mapLoopKeep (hw : valid w) (h : Caller i s src info x)
    (a : MapAt i s 0x206340 page stop y) (p : Page page stop)
    (space : Space i y.ram) (fr : Frame UserState.Protected m y.ram)
    (k : Nat) (eq : pagesLeft page stop = k) :
    HighCert.PublicTrack w D (journal i) (charge i k page m) y
      (fun t => MapExit i s page stop (grow i k page m) y t ∧ OldBytes i y.ram t.ram) := by
  induction k generalizing page m y with
  | zero => have := p.left; omega
  | succ k ih =>
    rw [charge,grow]
    refine (mapRoundKeep hw h a p space fr).bind ?_
    rintro z ⟨r,kept⟩
    have next : pagesLeft (page+4096) stop = k := by have := p.left; omega
    by_cases more : (page+4096).toNat < stop.toNat
    · have cursor := r.next
      rw [mapNext,ite_eq_left more] at cursor
      refine (ih cursor (p.next more) r.change.space r.change.tables next).weaken ?_
      rintro u ⟨rest,framed⟩
      exact ⟨r.follow p rest,fun va sm old =>
        (framed va sm (r.change.prior va sm old)).trans (kept va sm old)⟩
    · have done : k = 0 := by unfold pagesLeft at next; omega
      rw [done,charge,grow]
      exact .done ⟨r.last p more,kept⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
