import Kernel.Proofs.PrepMsrPair
import Kernel.Proofs.PrepCertLift

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepMsr
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {s t u : GrubBoot.State}

namespace Final

abbrev AtCall (w : InitialWorld) (l : Loader) (orig : Ram) (e : PlatformEnv)
    (hw : Hardware) (s : GrubBoot.State) :=
  PrepCert.Arrived w l orig e hw (PrepJoin.initialized c6iMetalLayout) s
    (fun x => x = target s.cpu.external (bootSecretKeyLen w))

abbrev Output (w : InitialWorld) (l : Loader) (orig : Ram) (s t : GrubBoot.State) : Prop :=
  PrepJoin.Arrived w t ∧ PrepPlan.Safe w l orig t ∧ t.pci = s.pci ∧
    Frame (fun p => ¬ PrepNmi.Scratch false p)
      (memStore s.cpu.external 0x123fff8 (0x20039c#64)) t.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem call_guard {m : Ram} (bank : Backed m ⟨0x100000,0x3ff00000⟩) (len : Nat) :
    (PrepCert.Form.call 0x7c64).guard (target m len) := by
  change PrepCert.Store (memStore m 0x123fff8 (2#64)) ((argument len)[4]-8) 8 ∧
    (0x208000 : Addr).toNat < 2^30
  rw [argument_sp]
  exact ⟨PrepRam.stack_store (LoaderSpan.backed_store bank 0x123fff8 (2#64))
    (by decide) (by decide),by decide⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem call_eval (m : Ram) (len : Nat) (q : Sample) :
    (PrepCert.Form.call 0x7c64).eval (target m len) q =
      ⟨0x208000,PrepJoin.registers len,2,.store 0x123fff8 (0x20039c#64)⟩ := by
  change (⟨0x208000,(argument len).set 4 ((argument len)[4]-8),2,
    .store ((argument len)[4]-8) (0x20039c#64)⟩ : Effect) = _
  rw [argument_sp]
  exact congrArg (fun r => (⟨0x208000,r,2,.store 0x123fff8 (0x20039c#64)⟩ : Effect))
    (call_regs len)

theorem call_move_backed (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩)
    (cur : AtCall w l orig e hw s t) (a : Option AsyncSignal)
    (clear : (raiseCpuSignal a t.cpu).Current_Event ≠ .NMI_Event) :
    ∃ u, PrepPlan.Move e hw a t u ∧ PrepPlan.Safe w l orig u ∧ Output w l orig s u ∧
      Backed u.cpu.external ⟨0x100000,0x3ff00000⟩ := by
  obtain ⟨x,rfl,matchView⟩ := cur.out
  obtain ⟨g,same⟩ := call_site.stable matchView (call_guard bank _)
  obtain ⟨u,q,move,pci,_,ok,book,rt⟩ :=
    call_site.move (s := t) cur.boundary a clear matchView.pc g
  rw [same q,call_eval] at ok rt
  have safe : PrepPlan.Safe w l orig u := rt.safe cur.safe ok
    (show inText 0x208000 by unfold inText; decide)
    (PrepRam.stack_permit (a := 0x123fff8) (0x20039c#64) (by decide) (by decide))
  have fixed := (cur.fixed.raise a).record (len := 5) (use := .push) (f := fun _ => true) book
  have ip : (raiseCpuSignal a t.cpu).RIP = 0x200397 :=
    (congrArg View.pc (PrepCert.project_raise a t.cpu)).trans matchView.pc
  have next : u.cpu.Next_IP = BitVec.add (raiseCpuSignal a t.cpu).RIP 5#64 :=
    congrArg (·.Next_IP) book
  have branch : u.cpu.Branch_Taken = true := congrArg (·.Branch_Taken) book
  have event : u.cpu.Current_Event = (raiseCpuSignal a t.cpu).Current_Event :=
    congrArg (·.Current_Event) rt.fixed
  have ram : u.cpu.external = memStore t.cpu.external 0x123fff8 (0x20039c#64) := by
    rcases a with _ | (_ | _) <;> exact rt.ram
  refine ⟨u,move,safe,⟨⟨fixed,rt.pc,?_,branch,rt.regs,rt.flags,?_⟩,safe,pci.trans cur.pci,?_⟩,?_⟩
  · rw [next,ip]
    rfl
  · rw [event]
    exact (cur.boundary.raise a).event.imp_right (fun h => h.resolve_right clear)
  · rw [ram]
    exact (overwritten _).trans (matchView.mem.storeBoth 0x123fff8 (0x20039c#64))
  · rw [ram]
    exact LoaderSpan.backed_store (cur.backed bank) 0x123fff8 (0x20039c#64)

theorem enterBacked (he : EnvValid c6iMetalLayout e) (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩)
    (cur : AtCall w l orig e hw s t) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l orig) t
      (fun u => Output w l orig s u ∧ Backed u.cpu.external ⟨0x100000,0x3ff00000⟩) := by
  refine PrepJoin.Stage.interruptible (AtCall w l orig e hw s) cur (fun h => h.safe)
    (fun h => call_move_backed bank h) ?_
  intro v h a b pending
  obtain ⟨x,hx,matchView⟩ := h.out
  have ip : v.cpu.RIP = 0x200397 := matchView.pc.trans (congrArg View.pc hx)
  obtain ⟨d,y,enter,first,leave,last,bd,ctx,res,clear⟩ :=
    PrepNmi.roundtrip he h.boundary h.safe h.context (call_site.active (s := v) ip) a b pending
  exact ⟨d,y,enter,first,leave,⟨h.toRetained.resume rfl last bd ctx res,
    x,hx,matchView.trans (PrepCert.restored res)⟩,clear⟩

end Final

theorem finishBacked (he : EnvValid c6iMetalLayout e) (hb : PrepCert.Boundary e hw s.cpu)
    (ctx : PrepNmi.Context false s.cpu) (safe : PrepPlan.Safe w l orig s)
    (fixed : PrepJoin.Fixed s.cpu) (upper : Upper s.cpu.GPR)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩)
    (flags : clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS) = 2)
    (df : DirectionFlagClear s.cpu.RFLAGS) (rsp : s.cpu.GPR[4] = 0x1240000)
    (rdx : s.cpu.GPR[2] = BitVec.ofNat 64 (bootSecretKeyLen w)) (ip : s.cpu.RIP = 0x200371)
    (rax : s.cpu.GPR[0] = 0) (rcx : s.cpu.GPR[1] = 0) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      PrepJoin.Arrived w t ∧ PrepPlan.Safe w l orig t ∧ t.pci = s.pci ∧
      Frame (fun p => ¬ PrepNmi.Scratch false p)
        (memStore s.cpu.external 0x123fff8 (0x20039c#64)) t.cpu.external ∧
      Backed t.cpu.external ⟨0x100000,0x3ff00000⟩) := by
  have cert := Final.toCall w l (PrepCert.project s.cpu) upper bank flags df rsp rdx ip rax rcx
  refine (cert.lift (s := s) he hb safe ctx fixed).bind fun post =>
    (Final.enterBacked he bank post).weaken ?_
  rintro _ ⟨⟨arrived,ok,pci,frame⟩,backed⟩
  exact ⟨arrived,ok,pci,frame,backed⟩

theorem finish (he : EnvValid c6iMetalLayout e) (hb : PrepCert.Boundary e hw s.cpu)
    (ctx : PrepNmi.Context false s.cpu) (safe : PrepPlan.Safe w l orig s)
    (fixed : PrepJoin.Fixed s.cpu) (upper : Upper s.cpu.GPR)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩)
    (flags : clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS) = 2)
    (df : DirectionFlagClear s.cpu.RFLAGS) (rsp : s.cpu.GPR[4] = 0x1240000)
    (rdx : s.cpu.GPR[2] = BitVec.ofNat 64 (bootSecretKeyLen w)) (ip : s.cpu.RIP = 0x200371)
    (rax : s.cpu.GPR[0] = 0) (rcx : s.cpu.GPR[1] = 0) :
    PrepJoin.Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      PrepJoin.Arrived w t ∧ PrepPlan.Safe w l orig t ∧ t.pci = s.pci ∧
      Frame (fun p => ¬ PrepNmi.Scratch false p)
        (memStore s.cpu.external 0x123fff8 (0x20039c#64)) t.cpu.external) := by
  refine (finishBacked he hb ctx safe fixed upper bank flags df rsp rdx ip rax rcx).weaken ?_
  rintro _ ⟨arrived,ok,pci,frame,_⟩
  exact ⟨arrived,ok,pci,frame⟩

end Kernel.Proofs.Direct.PrepMsr
