import Kernel.Proofs.ProcRecoveryLoadSegment
import Kernel.Proofs.ProcRecoveryLoadFrame
import Kernel.Proofs.UserMapRunPagePost

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Space (i : Fin 16) (m : Ram) : Prop where
  layout : LayoutWords m
  tree : UserState.Tree m i
  backed : UserRun.SlotBacked m i

def nested (i : Fin 16) (s p : Addr) :=
  outside i s p ∨ Window (s.toNat-112) 128 p

def pushed (s ret : Addr) (m : Ram) := memStore m (s-120) ret

structure MapCall (i : Fin 16) (s page stop : Addr) (y z : View) : Prop where
  call : MapCaller i page (s-120) 0x20634b z
  bp : z.regs[5] = s
  proc : z.regs[12] = Transport.proc .pinned i
  addr : z.regs[3] = page
  last : z.regs[14] = stop
  mem : z.ram = pushed s 0x20634b y.ram

variable {i : Fin 16} {s src info page stop ret : Addr} {x y z u : View} {m : Ram}

theorem Page.small (v : Page page stop) : Small page :=
  ⟨v.low,by have := v.more; have := v.high; omega⟩

theorem Caller.space (h : Caller i s src info x) : Space i x.ram :=
  ⟨h.layout,h.tree,h.slot⟩

theorem Caller.pushFrame (h : Caller i s src info x) (m : Ram) (ret : Addr) :
    Frame (fun p => ¬ Window (s.toNat-120) 8 p) m (pushed s ret m) := by
  have a : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have := h.stack
  have := h.dest
  have := h.high
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
    fun _ f lo hi => f ⟨by omega,by omega⟩

theorem Caller.pushTables (h : Caller i s src info x) (m : Ram) (ret : Addr) :
    Frame UserState.Protected m (pushed s ret m) := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  refine (h.pushFrame m ret).mono ?_
  intro p hp bad
  unfold UserState.Protected BootPT.area Descriptors.Area at hp
  unfold Window at bad
  omega

theorem Caller.pushNested (h : Caller i s src info x) (m : Ram) (ret : Addr) :
    Frame (nested i s) m (pushed s ret m) := by
  have := h.low
  refine (h.pushFrame m ret).mono ?_
  intro p hp bad
  unfold nested outside Window at hp
  unfold Window at bad
  omega

theorem Space.pushed (h : Caller i s src info x) (a : Space i m) (ret : Addr) :
    Space i (Load.pushed s ret m) := by
  refine ⟨a.layout.frame ((h.pushFrame m ret).mono ?_),
    a.tree.frame ((h.pushTables m ret).mono fun p hp => .inl (UserState.pages_area i p hp)),
    fun p hp => memStore_isSome _ _ _ p (a.backed p hp)⟩
  intro p hp bad
  have := h.low
  unfold layoutArea Window at hp
  unfold Window at bad
  omega

theorem Base.returnSlot (b : Base i s y) :
    y.regs[4] - 8#64 = s-120 := by rw [b.sp]; bv_omega

theorem mapCall (h : Caller i s src info x) (a : MapAt i s 0x206340 page stop y)
    (p : Page page stop) (space : Space i y.ram) :
    Cert 3 y (MapCall i s page stop y) := by
  have saved := a.toBase.returnSlot
  have e : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have l := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have after := space.pushed h 0x20634b
  apply Cert.atPc a.ip
  direct_step ip206340
  direct_step ip206343
  direct_call ip206346 to 0x2053e0 return 0x20634b
  · rw [saved]; exact h.stackArea 120 8 (by decide) (by decide)
  apply Cert.done
  refine ⟨⟨⟨⟨?_,?_,by omega,by omega,?_,by decide,?_,?_⟩,rfl,?_,by omega,?_⟩,
    p.small,p.aligned⟩,?_,?_,?_,?_,?_⟩
  · simpa using a.addr
  · simp [saved]
  · simp [saved,word64_at]
  · simpa [pushed,saved] using after.layout
  · simpa [pushed,saved] using after.tree
  · simpa using a.proc
  · simpa [pushed,saved] using after.backed
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.addr
  · simpa using a.last
  · simp [saved,pushed]

end Kernel.Proofs.Direct.ProcRecovery.Load
