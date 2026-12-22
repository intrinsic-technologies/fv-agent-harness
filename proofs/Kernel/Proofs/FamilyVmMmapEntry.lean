import Kernel.Proofs.FamilyVmBrkRun
import Kernel.Proofs.FamilyVmMmapReject

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep)
open Kernel.Proofs.Direct.Schedule (cell procTF)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {x u : View} {t : TraceStates} {j : Nat} {ip : Addr}

theorem mmapRouted (o : Origin t j s ip x) (nr : regRax (t j).cpu = 19) :
    SysTransition.History.Safe.Proof 185 x (fun u =>
      ∃ y, Fresh s x y ∧ SysTransition.Handler y 19 0x200cae u) := by
  apply AvoidCert.bind (k := 23) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x208444 (number y) 10 :=
    num.symm ▸ SysTransition.History.Safe.routeMmap
  apply AvoidCert.bind (k := 4)
    (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply AvoidCert.bind (k := 2) (SysTransition.History.Safe.mmap_arguments f.toCaller h)
  rintro v ⟨args,more,pc⟩
  apply (SysTransition.History.Safe.tail208452 pc (args.stack f.toCaller)).weaken
  rintro u ⟨target,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ args.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (k : Nat) (hk : k < 32) (other : k ∉ [4,5]) : u.regs[k] = v.regs[k] := by
    rw [regs]
    exact popped_keep v k hk other
  refine ⟨y,f,target,?_,keep,mem.trans args.mem,?_⟩
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans args.first,
      (stable 2 (by decide) (by decide)).trans args.second,
      (stable 1 (by decide) (by decide)).trans args.third,?_,sp,rfl⟩
    intro mm
    exact ⟨(stable 8 (by decide) (by decide)).trans (more mm).1,
      (stable 9 (by decide) (by decide)).trans (more mm).2⟩
  · rw [sp,mem,args.mem,f.toCaller.returnWord]

omit [Kernel.Proofs.NetworkConfig] in
theorem handlerWords19 {y : View} (f : Fresh s x y) (h : SysTransition.Handler y 19 0x200cae u) :
    ∀ k, k < 22 → WordAt u.ram (cell (procTF s) k) (SysTransition.trapWord x.regs k) := by
  have fr : Frame (fun q => ¬ Window 0x123ff10 8 q) y.ram u.ram := by
    rw [h.mem,SysTransition.pushed,f.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    apply hq
    change 0x123ff10 ≤ q.toNat at lo
    change q.toNat < 0x123ff10 + 8 at hi
    unfold Window
    omega
  intro k hk
  refine (f.words k hk).frame fr fun q hq => ?_
  have pos := cellByte s hk hq
  have sl := s.isLt
  unfold Window
  omega

theorem mmapStartJ (o : Origin t j s ip x) (num : regRax (t j).cpu = 19) :
    JRun s 185 x (fun u => Started s 19 x u ∧
      ∀ k, k < 22 → WordAt u.ram (cell (procTF s) k) (SysTransition.trapWord x.regs k)) :=
  (JRun.cert s (toJournal (mmapRouted o num))).weaken fun _ h => by
    obtain ⟨y,f,hd⟩ := h
    exact ⟨started o f ((f.user _ o.regs).1.trans num) hd,handlerWords19 f hd⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
