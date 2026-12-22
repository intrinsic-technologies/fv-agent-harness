import Harness.Proofs.ForkParent

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

open SchedVendor

theorem saveFpFlow (o : Ordinary r) (here : Sched.Here r k root 0x2074b0)
    (hw : Sched.Hardware r) (di : reg (stage r k) 7 = Roles.procAddr src)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    OfilePutResult r k (k+2) root ret sp (ProcRange src 0 416) ∧ Sched.ExecutedFX r k false := by
  have ok := hw.save here di
  obtain ⟨leaf,fx⟩ := ctx_save_fp o here ok di ptr top low
  refine ⟨⟨leaf.atEnd.dest,leaf.ptr,fun j _ ne => leaf.regs j ne,?_⟩,fx⟩
  have same (x : Word) : Sched.area (Sched.proc src) 416 x.toNat ↔ ProcRange src 0 416 x := by
    unfold Sched.area ProcRange; rw [Sched.procNat]; omega
  have fl := leaf.trail
  refine ⟨fl.order,fl.quiet,?_,fun j lo hi x hx off => fl.tick j lo hi x hx (off ∘ (same x).mp),
    fun x hx off => fl.frame x hx (off ∘ (same x).mp),?_⟩
  · obtain ⟨walk,regs,_⟩ := Sched.saveStep o here ok di
    have c := top.above (Nat.le_refl _) (mem' := M r (k+1)) (by
      intro x lo hi; exact walk.trail.byte x (.inl hi) (by
        unfold Sched.area; rw [Sched.procNat]; have := top.lo; omega))
    have tail := leave o walk.atEnd.dest ((regs 4).trans ptr) c low Sched.bytes2074b4
    apply tail.still.high.fixed.trans
    letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root
    obtain ⟨v,run,_,res,_⟩ := fx
    have w := here.dest.ready
    have arg : (stage r k).GPR[7] = Sched.proc src := di
    have bd : (Sched.proc src).toNat + 416 ≤ 0x1600000 := by rw [Sched.procNat]; omega
    obtain ⟨frame,_⟩ := ctx_save_fp_frame _ _ _ v here.dest.pc w.toReady ok.em ok.ts ok.fxsr
      (Sched.bytes2074b0.fetch here.dest.code).bytesAt (by change _ ≤ 2^32; decide)
      (by rw [arg]; unfold ceiling; omega) ok.mapping run
    rw [res]; change fixedPart (retEntry v) = _
    rw [frame.cpu]
    change fixedPart {stage r k with Repeat_String_Operation := false} = _
    rw [←w.running.repeatClear]
  · intro x hx old
    by_cases inside : ProcRange src 0 416 x
    · apply leaf.atEnd.bank.live; left; unfold ProcRange at inside; omega
    · rw [fl.frame x hx (inside ∘ (same x).mp)]; exact old

def SaveMask (sp : Word) (src : Fin 16) (x : Word) :=
  StackPart sp x ∨ ProcRange src 0 416 x

theorem saveParent (o : Ordinary r) (h : Reached r k root 0x201455)
    (ptr : reg (stage r k) 4 = sp) (bx : reg (stage r k) 3 = Roles.procAddr src)
    (sel : reg (stage r k) 14 = num dst.val) (live : LiveTables (M r k))
    (hw : Sched.Hardware r) (bank : Sched.Bank r k) (bound : sp.toNat ≤ 0x1600000)
    (room : Cell (M r k) (sp-8)) :
    ∃ l, Reached r l root 0x20148c ∧ Flow r k l (SaveMask sp src) ∧
      ForkRegs r l sp (childOffset dst) (reg (stage r k) 13) dst src ∧
      (ownerWord (M r k) = slotWord src → Sched.ExecutedFX r (k+12) false) := by
  obtain ⟨d,st,g⟩ := parentIndex o h ptr bx sel live
  by_cases eq : ownerWord (M r k) = slotWord src
  · rw [ite_eq_left eq] at d
    have mv : Changed r (k+10) root 0x201487 7 (reg (stage r (k+10)) 3) :=
      mov64RRStep o d 0x48 0xdf (by decide) rfl b201484
    have pre : Flow r k (k+11) (StackPart sp) := .plain (st.trans mv.still)
    have gm := g.change mv (by decide)
    have t := call o mv.dest (by rw [gm.sptr]) (pre.cell room) 0x6024 b201487 (by decide)
    have fl := pre.trans (Flow.push t (sub8Bound room))
    obtain ⟨res,fx⟩ := saveFpFlow o ⟨t.dest,keepBank bank fl (by intro x hx; have := hx.2; omega)⟩ hw
      ((t.regs 7 (by decide)).trans (mv.val.trans g.bx)) t.ptr ⟨t.keep (pre.cell room),t.top⟩ (by decide)
    exact ⟨_,res.dest,fl.join res.flow,gm.call t res,fun _ => fx⟩
  · rw [ite_eq_right eq] at d
    exact ⟨_,d,.plain st,g,fun hit => False.elim (eq hit)⟩

end Channel
end JobChannel.HTTPS.Agent.Low
