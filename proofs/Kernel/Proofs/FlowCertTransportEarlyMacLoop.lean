import Kernel.Proofs.FlowCertTransportEarlyMacStore
import Kernel.Proofs.FlowCertTransportEarlyHost
import Kernel.Proofs.NicAdminMacAdopt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec EgressRun NicAdmin NicAdmin.Mac.Copy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.NicAdmin.Mac.Copy.get
early_guard_full Kernel.Proofs.Direct.NicAdmin.Mac.Copy.advance

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {v : Fin 6}

theorem macLoadKept (pre : NicAdmin.Mac.Copy.Loop w e sig b₀ a v.val i b)
    (he : EnvValid c6iMetalLayout e) (bx : a.cpu.GPR[3] = 0x123fe98) :
    Resume.PlanCost e sig (Kept (Logged w e sig b₀)) 1 i b (Loaded w e sig b₀ a v) := by
  have pc : (view b).pc = 0x209a74 := pre.2.1.trans (ite_eq_right (Nat.ne_of_lt v.isLt))
  have base : (view b).regs[3] = 0x123fe98 := (pre.1.keep 3 (by decide) (by decide)).trans bx
  have cert := Local.Kernel.Proofs.Direct.NicAdmin.Mac.Copy.get (i := v) pc base pre.2.2 pre.1.src
  have path := guarded (i := i) (sig := sig) he pre.1.ready cert.direction
  apply ((pcHistory path).map (Q := Kept (Logged w e sig b₀)) fun _ _ _ _ _ q =>
    q.relabel (.guarded q.logged)).weaken
  rintro j c ⟨span,_,dir,live,y,⟨ip,regs,ram⟩,mt,fr⟩
  have rc : c.cpu.GPR = (view b).put 1 ((MacLog.byte w v).toBitVec.setWidth 64) :=
    mt.regs.trans regs
  rw [ram] at fr
  refine ⟨pre.1.readOnly span dir live ?_ fr,mt.pc.trans ip,?_,?_⟩
  · intro l bound off
    have ne : 1 ≠ l := fun eq => off (by simp [eq])
    simp [rc,View.put,view,ne]
  · simp [rc,View.put,view,pre.2.2]
  · simp [rc,View.put]

theorem macCycleKept (pre : Loaded w e sig b₀ a v i b) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Kept (Logged w e sig b₀)) 3 i b (NicAdmin.Mac.Copy.Loop w e sig b₀ a (v.val+1)) := by
  have full := macStoreKept (i := i) (sig := sig) (v := v) he pre.1.ready pre.2.1 pre.2.2.1
    pre.2.2.2
  refine ((rawHistoryKept full).map (Q := Kept (Logged w e sig b₀)) fun _ _ _ _ _ q =>
    q.relabel (q.logged.1.logged pre.1.phase pre.1.ready.cpu.world pre.1.state pre.1.idle)).bind (m := 2) ?_
  rintro k d ⟨span,_,out⟩
  have saved := pre.1.put (span.map fun _ _ _ _ _ q => q.1) out
  have ax : (view d).regs[0] = index v.val := by
    change d.cpu.GPR[0] = _
    rw [out.regs,pre.2.2.1]
  have cert := Local.Kernel.Proofs.Direct.NicAdmin.Mac.Copy.advance (x := view d) (i := v) out.pc ax
  have path := guarded (i := k) (sig := sig) he saved.ready cert.direction
  apply ((pcHistory path).map (Q := Kept (Logged w e sig b₀)) fun _ _ _ _ _ q =>
    q.relabel (.guarded q.logged)).weaken
  rintro j c ⟨tail,_,dir,live,y,⟨ip,regs,ram⟩,mt,fr⟩
  have rc : c.cpu.GPR = (view d).put 0 (index (v.val+1)) := mt.regs.trans regs
  rw [ram] at fr
  refine ⟨saved.readOnly tail dir live ?_ fr,mt.pc.trans ip,?_⟩
  · intro l bound off
    have ne : 0 ≠ l := fun eq => off (by simp [eq])
    simp [rc,View.put,view,ne]
  · simp [rc,View.put]

theorem macLoopKept (pre : NicAdmin.Mac.Copy.Loop w e sig b₀ a n i b) (he : EnvValid c6iMetalLayout e)
    (bx : a.cpu.GPR[3] = 0x123fe98) (remaining : Nat) (total : n + remaining = 6) :
    Resume.PlanCost e sig (Kept (Logged w e sig b₀)) (4 * remaining) i b
      (NicAdmin.Mac.Copy.Loop w e sig b₀ a 6) := by
  induction remaining generalizing n i b with
  | zero =>
    have h : n = 6 := by omega
    subst n
    exact .here pre
  | succ r ih =>
    let v : Fin 6 := ⟨n,by omega⟩
    rw [show 4*(r+1) = 1 + (3 + 4*r) by omega]
    refine (macLoadKept (v := v) pre he bx).bind (m := 3 + 4*r) ?_
    intro j c loaded
    refine (macCycleKept loaded he).bind (m := 4*r) ?_
    intro k d back
    exact ih back (by change n+1+r = 6; omega)

theorem macAdoptKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (fresh : RunMac.Fresh w e sig b₀ i) (hist : NicAdmin.History w e sig b₀ i b)
    (idle : FlowCert.AdminIdle b.nic.dev) (head : b.nic.dev.adminHead = 2)
    (ok : b.nic.dev.ctrl.failed = false) (validMac : w.deviceMac.isValidUnicast = true)
    (src : Source w b.cpu.external) (ip : b.cpu.RIP = 0x209a74)
    (bx : b.cpu.GPR[3] = 0x123fe98) (ax : b.cpu.GPR[0] = index 0) :
    Resume.PlanCost e sig (Kept (Logged w e sig b₀)) 24 i b (Copied w e sig b₀ b) := by
  have phase : CopyPhase w e sig b₀ i 0 := by
    apply CopyPhase.ofFresh fresh _ _ _ validMac
    all_goals rw [hist.state]
    · exact hist
    · exact head
    · exact ok
  have entry : NicAdmin.Mac.Copy.Loop w e sig b₀ b 0 i b :=
    ⟨⟨h.toReady,hist.state,phase,fresh.checked,idle,rfl,src,.refl _ _,.refl _,⟨rfl,rfl⟩⟩,ip,ax⟩
  apply (rawHistoryKept (macLoopKept entry he bx 6 rfl)).weaken
  rintro j c ⟨path,_,out,pc,_⟩
  have live := ready_quiet h out.ready (path.map (fun _ _ _ _ _ q => q.1.1))
    (out.frame.mono fun _ hp => NicAdmin.Mac.Copy.Kept.table h.cpu.world hp)
  exact ⟨live,pc,out.state,out.phase.admin.covers,out.phase.finish.1,out.checks,out.equal,
    out.dev,out.keep,out.frame,out.strings⟩

end Kernel.Proofs.Direct.NetRun.Early
