import Harness.Proofs.ProcessTransportProtectedDepthSpec
import Harness.Proofs.ProcessTransportProtectedStableStack
import Harness.Proofs.HighAdmitDepthCopy
import Harness.Proofs.HighAdmitCleanLib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (libSpill)
open Secure.Setup (prefixChange prefixData)

theorem stableCopyCallApartDepth : StableCopyCallApartDepth := by
  intro σ mem bindings trans event model data sep stack s t i j n vs bs p call cert safe
    limit room source text apart bound count low area target
  have enter : CleanProtectedWalk s t ∧ StableWalk (stackPtr s).toNat s t := by
    letI : SiteScope := SiteScope.noFill
    exact stablePush cert call (by omega) (by decide)
  obtain ⟨pt,dt,ct⟩ := Clock.pushedFrame p call
  have dist : (stackPtr t).toNat + 8 = (stackPtr s).toNat := dt.rsp
  have high : Binary.floor + 8 ≤ (stackPtr t).toNat := pt.bank.free.1
  have small := (stackPtr s).isLt
  have dst := call.keep 7 (by decide)
  have src := call.keep 6 (by decide)
  have w : WritableRange t (gpr t 7) bs.length := by rw [dst]; exact room.move ct
  have rd : ByteSource t (gpr t 6) bs := by
    rw [src]
    rcases apart.1 with before | after
    · exact source.move ct (by omega) (by omega)
    · exact source.higher ct after apart.2.2
  obtain ⟨layout,input⟩ := copyLayout pt (Nat.lt_of_lt_of_le limit p.wide) w rd
    (by rw [dst]; exact text) (by
      rw [dst,src]
      exact ⟨by have := apart.1; omega,apart.2⟩) (by rw [dst]; exact bound)
  have dest : ∀ k, k < bs.length → CopyArea (bump (gpr t 7) k) := by
    intro k lt
    unfold CopyArea
    left
    rw [w.address lt,dst]
    omega
  have above : Launch.Machine.srcEnd ≤ (pushAddr t).toNat := by
    rw [pushAddr,BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr t).toNat; omega)]
    change Launch.Machine.srcEnd ≤ (stackPtr t).toNat - 8
    omega
  obtain ⟨u,r,path,stable,depth⟩ := stableMemcpyRetWithDepth (top := (stackPtr s).toNat)
    above (by rw [pt.bank.top]; exact target) dest (pt.site Ulib.memcpyFound) layout input
    ((call.keep 2 (by decide)).trans count) (by unfold Binary.floor at bound; omega)
    (by rw [pt.bank.top]; exact safe) (by omega) (by omega) (by rw [dst]; omega)
  have clean := CleanProtectedWalk.join enter.1 (CleanProtectedWalk.ofReturn path r)
  have walk := CertWalk.cons (CleanProtectedWalk.step cert) path.walk
  let a : X86.State σ := {t with external := libSpill t}
  have m : a.external = libSpill t := rfl
  have spill := copySpill pt m
  have after := prefixChange w m r.mem (Nat.le_refl _)
  have written : Resident u.external (gpr t 7) bs :=
    fun k lt => prefixData w m spill (Nat.le_refl _) r.mem k lt lt
  rw [dst] at after written
  have pre := (ct.expand (a := (stackPtr s).toNat-16) (by omega) (Nat.le_refl _)).then
    (spill.expand (by omega) (by omega))
  have together := (pre.expand (a := (gpr s 7).toNat) (by omega) (Nat.le_refl _)).then
    (after.expand (Nat.le_refl _) (by omega))
  have sp := r.sp.trans dt.one
  refine ⟨u,⟨?_,walk⟩,clean,enter.2.join stable,
    DepthWalk.cons call.step (Nat.le_refl _) depth⟩
  refine ⟨⟨p.next together text,p.wide,r.ready,r.rip.trans pt.bank.top,
    p.bank.next sp together (Nat.le_refl _)⟩,walk.forget,
    sp,?_,r.value.trans dst,written,⟨a,pre,after⟩⟩
  intro reg ok
  have prop : ∀ j ∈ preserved, j ∉ ([4] : List Reg) := by decide
  exact (r.saved reg ok).trans (call.keep reg (prop reg ok))

theorem stableCopyCallDepth : StableCopyCallDepth := by
  intro σ mem bindings trans event model data sep stack s t i j n vs bs p call cert safe
    limit room source text before bound count low area target
  have floorLe : Binary.floor ≤ Launch.Machine.srcEnd := by decide
  have := (gpr s 7).isLt
  exact stableCopyCallApartDepth p call cert safe limit room source text
    ⟨.inl (by omega),.inl before,by omega⟩ bound count low area target

end JobChannel.HTTPS.Agent.ServiceElf.Transport
