import Harness.Proofs.ProcessTransportCursorSiteResult

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def SiteRange (r : KernelRun) (t a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → ExecutesSite r t i

variable {r : KernelRun} {t a b c : Nat}

theorem SiteRange.join (l : SiteRange r t a b) (u : SiteRange r t b c) :
    SiteRange r t a c := by
  intro i lo hi
  by_cases before : i < b
  · exact l i lo before
  exact u i (Nat.le_of_not_lt before) hi

theorem SiteRange.empty (zero : ∀ d : Fin (b - a), siteLength (a + d.val) = 0) :
    SiteRange r t a b := by
  intro i lo hi j s u bytes h
  have size := zero ⟨i-a,by omega⟩
  change siteLength (a+(i-a)) = 0 at size
  rw [Nat.add_sub_of_le lo,h.size] at size
  exact False.elim ((Nat.ne_of_gt h.positive) size)

theorem SiteRange.one (site : ExecutesSite r t a)
    (zero : ∀ d : Fin (b - (a+1)), siteLength (a+1+d.val) = 0) : SiteRange r t a b := by
  intro i lo hi
  by_cases eq : i = a
  · subst i
    exact site
  exact SiteRange.empty (r := r) (t := t) (a := a+1) (b := b) zero i (by omega) hi

end JobChannel.HTTPS.Agent.ServiceElf.Transport
