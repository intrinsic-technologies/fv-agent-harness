import Kernel.Proofs.UserCopyDispatchStart

namespace Kernel.Proofs.Direct.CopyGuard.Dispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def routeCost (n : Nat) : Nat := if n ∈ [6,8,15,17,24,26] then 12 else 10

def cost (n : Nat) : Nat := if n = 19 then 23 else 9 + routeCost n + 2

def freshCost (n : Nat) := 162 + cost n

theorem routed (n : Nat) (bound : n < 34) :
    Route 0x2082af (landing n) (BitVec.ofNat 64 n) (routeCost n) := by
  by_cases eq0 : n = 0
  · subst n; exact routeRead
  by_cases eq1 : n = 1
  · subst n; exact routeWrite
  by_cases eq2 : n = 2
  · subst n; exact routeReadv
  by_cases eq3 : n = 3
  · subst n; exact routeWritev
  by_cases eq4 : n = 4
  · subst n; exact routeOpen
  by_cases eq5 : n = 5
  · subst n; exact routeClose
  by_cases eq6 : n = 6
  · subst n; exact routeLseek
  by_cases eq7 : n = 7
  · subst n; exact routeFstat
  by_cases eq8 : n = 8
  · subst n; exact routeStat
  by_cases eq9 : n = 9
  · subst n; exact routeLstat
  by_cases eq10 : n = 10
  · subst n; exact routeChmod
  by_cases eq11 : n = 11
  · subst n; exact routeGetdents64
  by_cases eq12 : n = 12
  · subst n; exact routeMkdir
  by_cases eq13 : n = 13
  · subst n; exact routeRmdir
  by_cases eq14 : n = 14
  · subst n; exact routeUnlink
  by_cases eq15 : n = 15
  · subst n; exact routeRename
  by_cases eq16 : n = 16
  · subst n; exact routeChdir
  by_cases eq17 : n = 17
  · subst n; exact routeGetcwd
  by_cases eq18 : n = 18
  · subst n; exact routeBrk
  by_cases eq19 : n = 19
  · subst n; exact routeMmap
  by_cases eq20 : n = 20
  · subst n; exact routeMunmap
  by_cases eq21 : n = 21
  · subst n; exact routeArchPrctl
  by_cases eq22 : n = 22
  · subst n; exact routeFork
  by_cases eq23 : n = 23
  · subst n; exact routeExecve
  by_cases eq24 : n = 24
  · subst n; exact routeWait4
  by_cases eq25 : n = 25
  · subst n; exact routeExitGroup
  by_cases eq26 : n = 26
  · subst n; exact routeKill
  by_cases eq27 : n = 27
  · subst n; exact routePipe2
  by_cases eq28 : n = 28
  · subst n; exact routeDup2
  by_cases eq29 : n = 29
  · subst n; exact routeFcntl
  by_cases eq30 : n = 30
  · subst n; exact routePoll
  by_cases eq31 : n = 31
  · subst n; exact routeGetpid
  by_cases eq32 : n = 32
  · subst n; exact routeClockGettime
  by_cases eq33 : n = 33
  · subst n; exact routeGetrandom
  omega

variable {i : Fin 16} {x : View} {ret : Addr}

theorem ordinary (call : Caller i ret x) (small : (number x).toNat < 34) :
    Begins (cost (number x).toNat) x (SlotModel.SysTransition.Handler x (number x).toNat ret) := by
  by_cases nr : number x = 19
  · have path : Route 0x2082af 0x208444 (number x) 10 := nr.symm ▸ routeMmap
    rw [nr]
    change Begins 23 x (SlotModel.SysTransition.Handler x 19 ret)
    apply Begins.bind (k := 4) (select call (by rw [nr]; decide) path)
    intro y h
    apply AvoidCert.bind (k := 2) (mmap_arguments call h)
    rintro z ⟨args,more,pc⟩
    exact call_handler call args more (by decide) pc
  have ne : (number x).toNat ≠ 19 := fun eq => nr (BitVec.eq_of_toNat_eq eq)
  rw [cost,ite_eq_right ne]
  have route := routed _ small
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at route
  have valid : (number x).toNat < 37 := by omega
  apply Begins.bind (k := 2) (select call valid route)
  intro y h
  exact call_handler call h.toArgs (fun eq => (nr eq).elim) valid
    (h.pc.trans (simple_pop _ small nr).symm)

end Kernel.Proofs.Direct.CopyGuard.Dispatch
