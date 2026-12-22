import Kernel.Proofs.IngressRunMaskDrop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions IngressFilter
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y a z l r b : PlatformState} {i : Nat} {o s u v : StepObs}
  {op : Form} {pc : Addr} {I : Invariant} {t q : BusCpu} {ps : List Addr}

structure MaskSites : Prop where
  mask : SlotModel.Site 0x2097bd maskOp
  test : SlotModel.Site 0x2097c0 testOp
  branch : SlotModel.Site 0x2097c3 branchOp
  discard : SlotModel.Site 0x209810 retryOp

inductive InFilter (w : InitialWorld) (e : PlatformEnv) (rx : Rx) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x y : PlatformState) : Prop where
  | checking {ps : List Addr} : Comparing w e rx sig b ps i x y → InFilter w e rx sig b i x y
  | masking : MaskState w e rx x y → InFilter w e rx sig b i x y
  | paused {l r : PlatformState} {o s : StepObs} :
      PrivateBacked x.cpu.external →
      SlotModel.KernelInterruption w e sig i x l o →
      SlotModel.KernelInterruption w (withRx e rx) sig i y r s →
      MaskState w e rx l r → InFilter w e rx sig b i x y

abbrev FilterControl : Strengthening := Stage (Outside InFilter)

theorem InFilter.priv (h : InFilter w e rx sig b i x y) : x.cpu.CPL = 0 := by
  cases h with
  | checking h =>
    cases h with
    | run _ _ _ left _ _ => exact left.ready.core.priv
    | interrupted _ p _ _ => exact p.priv.1
  | masking h => exact h.left.core.priv
  | paused _ p _ _ => exact p.priv.1

theorem MaskState.ordinary (h : MaskState w e rx x y)
    (ctx : Context I FilterControl w e rx sig b i x y)
    (left : BusStep e (raiseSignal (sig i) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig i) y) q)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) x))
    (site : SlotModel.Site pc op) (ip : x.cpu.RIP = pc)
    (guard : ∀ s : View, s.pc = pc → op.guard s)
    (read : ∀ (s : View) r, (op.eval s r).write = .none)
    (post : ∀ {l r}, Issued w e sig i x l op → Issued w (withRx e rx) sig i y r op →
      MaskResult w e rx l r) : Effects FilterControl w e rx sig b i x y t q := by
  have other : ¬ Resume.Pending (raiseSignal (sig i) y) := by
    rw [Resume.pending_raised,← h.aligned.pending,← Resume.pending_raised]
    exact clear
  have yp := h.same.symm.trans ip
  obtain ⟨fl,lx⟩ := issue site ip (guard _ ip) (read _) h.left h.lx clear left
  obtain ⟨fr,ry⟩ := issue site yp (guard _ yp) (read _) h.right h.ry other right
  apply ctx.filterEffects (PrivateBacked.high h.left) left right fl fr
  exact .inr ((post lx ry).imp_right InFilter.masking)

theorem MaskState.effects (h : MaskState w e rx x y) (sites : MaskSites)
    (ctx : Context I FilterControl w e rx sig b i x y)
    (left : BusStep e (raiseSignal (sig i) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig i) y) q) :
    Effects FilterControl w e rx sig b i x y t q := by
  by_cases go : Resume.Pending (raiseSignal (sig i) x)
  · have he := ctx.left.initial.2.1
    have hr := h.left.raise (sig i)
    obtain ⟨mid,l,o,s,p⟩ := SlotModel.kernelHandler (sig := sig) (k := i) he
      h.left.toReady h.lx.segments h.atIp.text ⟨go,hr.free,hr.run.movss⟩
    obtain ⟨aux,r,v,z,p',_⟩ := RunNmi.filterOther p he h.right.toReady h.ry.segments
      (h.same ▸ h.atIp.text) h.aligned.pending.mp
    have pre := PrivateBacked.high h.left
    have cut : InFilter w e rx sig b (i+1) mid aux :=
      .paused (RunNmi.slotInterruptBacked (.enter p) pre) (.leave p) (.leave p') (h.resume p p')
    exact RunNmi.interruptEffects ctx pre (.enter p) (.enter p') left right (.inr (.inr cut))
  cases h.atIp with
  | start ip mask pass =>
    exact h.ordinary ctx left right go sites.mask ip (fun _ _ => trivial) (fun _ _ => rfl)
      (h.applyMask ctx.pair ip mask pass)
  | test ip zero =>
    exact h.ordinary ctx left right go sites.test ip (fun _ _ => trivial) (fun _ _ => rfl)
      (h.test ctx.pair ip zero)
  | branch ip eq take =>
    refine h.ordinary ctx left right go sites.branch ip ?_ (fun _ _ => rfl) (h.branch ip eq take)
    intro s pc _
    rw [pc]
    decide +kernel
  | discard ip eq =>
    exact h.ordinary ctx left right go sites.discard ip (fun _ _ => trivial) (fun _ _ => rfl)
      (h.discard eq)

theorem Comparing.effects (h : Comparing w e rx sig b ps i x y) (sites : MaskSites)
    (ctx : Context I FilterControl w e rx sig b i x y)
    (left : BusStep e (raiseSignal (sig i) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig i) y) q) :
    Effects FilterControl w e rx sig b i x y t q := by
  cases ps with
  | nil => exact h.finish.state.effects sites ctx left right
  | cons pc ps =>
    exact h.advance ctx left right (fun _ _ k => .inr (.checking k)) (fun _ _ k => .inr (.checking k))

theorem InFilter.effects (h : InFilter w e rx sig b i x y) (sites : MaskSites)
    (ctx : Context I FilterControl w e rx sig b i x y)
    (left : BusStep e (raiseSignal (sig i) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig i) y) q) :
    Effects FilterControl w e rx sig b i x y t q := by
  cases h with
  | checking h => exact h.effects sites ctx left right
  | masking h => exact h.effects sites ctx left right
  | paused pre p k next =>
    exact RunNmi.interruptEffects ctx pre p k left right (.inr (.inr (.masking next)))

end Kernel.Proofs.Direct.RunIngress
