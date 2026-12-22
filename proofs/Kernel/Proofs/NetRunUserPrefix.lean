import Kernel.Proofs.NetRunAssembly
import Kernel.Proofs.FlowCertAssemblyUserIssue
import Kernel.Proofs.UserRunPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {f k l m j n : Nat} {ip sp : Addr} {up : Bool}

theorem Uncharged.servicePauses (h : Uncharged e sig b k a)
    (src : Assembly.User w e sig b k a 0) (p : Assembly.Here w e sig b k a)
    (launch : Registry.Launch (traceWith e sig b) f)
    (dev : RunService.Unused e sig b k a ∨ ∃ u, RunService.Marked e sig b u k a)
    (path : RunNmi.UserPauses 0 w e sig k a l c) :
    k ≤ l ∧ Uncharged e sig b l c ∧ Assembly.User w e sig b l c 0 ∧
      Assembly.Here w e sig b l c ∧
      (RunService.Unused e sig b l c ∨ ∃ u, RunService.Marked e sig b u l c) ∧
      ∀ t, k ≤ t → t < l → Obligation w e sig b t := by
  induction path with
  | nil => exact ⟨Nat.le_refl _,h,src,p,dev,fun _ lo hi => by omega⟩
  | @cons k j a d c last o r trip _ rest =>
    obtain ⟨enter,_,_,leave,post,_⟩ := h.delivered p launch src trip
    obtain ⟨_,_,middle⟩ := src.firstNmi p trip
    obtain ⟨edge,tick,ctl,user⟩ := src.nmiReturn p.atIndex trip middle dev
    have next := Assembly.hereNext middle edge tick.step ctl (.user user)
    obtain ⟨le,final,usr,here,device,later⟩ :=
      rest post user next (Assembly.initNmi p dev trip)
    refine ⟨by omega,final,usr,here,device,?_⟩
    intro t lo hi
    rcases Nat.eq_or_lt_of_le lo with rfl | more
    · exact enter
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt more) with rfl | after
    · exact leave
    · exact later t after hi

theorem Uncharged.loadPauses (h : Uncharged e sig b k a)
    (src : Assembly.User w e sig b k a 0) (p : Assembly.Here w e sig b k a)
    (launch : Registry.Launch (traceWith e sig b) f)
    (dev : RunService.Unused e sig b k a ∨ ∃ u, RunService.Marked e sig b u k a)
    (before : RunNmi.UserPauses 0 w e sig k a m (traceWith e sig b m))
    (load : UserRun.Transition w e sig b m (traceWith e sig b m) 0
      (traceWith e sig b (m+1)) (obsWith e sig b m))
    (cpu : UserRun.AtUser w sig (m+1) 0 (traceWith e sig b (m+1)))
    (pauses : RunNmi.UserPauses 0 w e sig (m+1) (traceWith e sig b (m+1)) l c)
    (history : Span e sig (UserRun.UserEdge w e sig b 0) k a (n+1) (traceWith e sig b (n+1)))
    (le : m ≤ n) :
    k ≤ l ∧ Uncharged e sig b l c ∧ Assembly.User w e sig b l c 0 ∧
      Assembly.Here w e sig b l c ∧ ∀ t, k ≤ t → t < l → Obligation w e sig b t := by
  obtain ⟨lo,pre,atLoad,cut,armed,early⟩ := h.servicePauses src p launch dev before
  have log := (history.traced p.atIndex p.covered).2.2 m lo (Nat.lt_succ_of_le le)
  have check := pre.service cut launch atLoad (log.user atLoad.cpu.ready.slot.user.cpl).1.attempt
  obtain ⟨_,moved,afterLoad⟩ :=
    atLoad.onInstruction cut load log cpu (Assembly.userDevice p.boot armed load)
  have after := pre.retire p.boot (UserRun.bar_prefix cut) load
  obtain ⟨later,done,usr,here,_,ticks⟩ :=
    after.servicePauses moved afterLoad launch (Assembly.initInstruction p.boot armed load) pauses
  refine ⟨by omega,done,usr,here,?_⟩
  intro t ht hi
  rcases Nat.lt_trichotomy t m with small | rfl | large
  · exact early t ht small
  · exact check
  · exact ticks t large hi

end Kernel.Proofs.Direct.NetRun
