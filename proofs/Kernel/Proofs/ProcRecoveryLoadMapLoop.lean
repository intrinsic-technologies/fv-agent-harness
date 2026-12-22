import Kernel.Proofs.ProcRecoveryLoadMapRound

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def pagesLeft (page stop : Addr) := (stop.toNat-page.toNat+4095)/4096

def grow (i : Fin 16) : Nat → Addr → Ram → Ram
  | 0, _, m => m
  | k+1, page, m => grow i k (page+4096) (updatedTable i page m)

def charge (i : Fin 16) : Nat → Addr → Ram → Nat
  | 0, _, _ => 0
  | k+1, page, m => roundCost m i page + charge i k (page+4096) (updatedTable i page m)

structure MapExit (i : Fin 16) (s page stop : Addr) (table : Ram) (y z : View) : Prop
    extends Base i s z where
  pc : z.pc = 0x206360
  change : Change i s y.ram table z.ram
  mapped : ∀ va : Addr, page.toNat ≤ va.toNat → va.toNat < stop.toNat → Mapped z.ram i va

variable {i : Fin 16} {s src info page stop size : Addr} {x y z u : View} {m t : Ram}
  {w : InitialWorld} {D : Addr → Prop} {j : Nat}

theorem charge_bound (i : Fin 16) (k : Nat) (page : Addr) (m : Ram) :
    charge i k page m ≤ 2116*k := by
  induction k generalizing page m with
  | zero => simp [charge]
  | succ k ih =>
    rw [charge]
    have := ih (page+4096) (updatedTable i page m)
    have := roundCost_bound m i page
    omega

theorem Page.left (p : Page page stop) :
    pagesLeft page stop = pagesLeft (page+4096) stop + 1 := by
  have := p.increment.1
  have := p.more
  unfold pagesLeft
  omega

theorem Round.last (r : Round i s page stop m y z) (p : Page page stop)
    (last : ¬ (page+4096).toNat < stop.toNat) :
    MapExit i s page stop (updatedTable i page m) y z :=
  ⟨r.next.toBase,by rw [r.next.ip,mapNext,ite_eq_right last],r.change,
    fun _ lo hi => p.covers r.mapped lo (by omega)⟩

theorem Round.follow (r : Round i s page stop m y z) (p : Page page stop)
    (rest : MapExit i s (page+4096) stop t z u) : MapExit i s page stop t y u := by
  refine ⟨rest.toBase,rest.pc,r.change.trans rest.change,?_⟩
  intro va lo hi
  by_cases current : va.toNat < (page+4096).toNat
  · have small : Small va := ⟨Nat.le_trans p.low lo,by have := p.high; omega⟩
    exact rest.change.prior va small (p.covers r.mapped lo current)
  · exact rest.mapped va (Nat.le_of_not_gt current) hi

theorem mapLoop (hw : valid w) (h : Caller i s src info x)
    (a : MapAt i s 0x206340 page stop y) (p : Page page stop)
    (space : Space i y.ram) (fr : Frame UserState.Protected m y.ram)
    (k : Nat) (eq : pagesLeft page stop = k) :
    HighCert.PublicTrack w D (journal i) (charge i k page m) y
      (MapExit i s page stop (grow i k page m) y) := by
  induction k generalizing page m y with
  | zero => have := p.left; omega
  | succ k ih =>
    rw [charge,grow]
    refine (mapRound hw h a p space fr).bind fun z r => ?_
    have next : pagesLeft (page+4096) stop = k := by have := p.left; omega
    by_cases more : (page+4096).toNat < stop.toNat
    · have cursor := r.next
      rw [mapNext,ite_eq_left more] at cursor
      exact (ih cursor (p.next more) r.change.space r.change.tables next).weaken
        fun _ rest => r.follow p rest
    · have done : k = 0 := by unfold pagesLeft at next; omega
      rw [done,charge,grow]
      exact .done (r.last p more)

theorem mapSegment (hw : valid w) (h : Caller i s src info x)
    (a : MapAt i s 0x206340 (firstPage t j) (Check.endVal t (phAt j)) y)
    (v : PhdrValid t (phAt j) size) (space : Space i y.ram)
    (fr : Frame UserState.Protected m y.ram) :
    let page := firstPage t j
    let stop := Check.endVal t (phAt j)
    let k := pagesLeft page stop
    HighCert.PublicTrack w D (journal i) (charge i k page m) y
      (MapExit i s page stop (grow i k page m) y) :=
  mapLoop hw h a (firstValid v) space fr _ rfl

end Kernel.Proofs.Direct.ProcRecovery.Load
