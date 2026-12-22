import Kernel.Proofs.ServiceReplay
import Kernel.Proofs.DmaRunSafeAdmin
import Kernel.Proofs.World

namespace Kernel.Proofs.Direct.Service.Replay
open X86.Machine Kernel.Proofs.Checked.Ena
openEnaInternals
openEnaReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Config} {m : Ram} {out : Nat}

private theorem slotScalar (addr : ∀ j < 64, cfg.writable (BitVec.ofNat 64 (out+j)))
    (s : Step cfg m) (off len v : Nat) (fits : off + len ≤ 64) :
    Physical.putField (erase s) (out + off) len v = erase (putField s (out + off) len v) := by
  apply scalar
  intro j hj
  rw [Nat.add_assoc]
  exact addr _ (by omega)

private theorem slotMac (addr : ∀ j < 64, cfg.writable (BitVec.ofNat 64 (out+j)))
    (s : Step cfg m) :
    Physical.putBytes (erase s) (out + 32) cfg.mac.toBytes =
      erase (putBytes s (out + 32) cfg.mac.toBytes) := by
  apply bytes
  intro j hj
  have mac : cfg.mac.toBytes.size = 6 := rfl
  rw [Nat.add_assoc]
  exact addr _ (by omega)

private theorem slotWords (addr : ∀ j < 64, cfg.writable (BitVec.ofNat 64 (out+j)))
    (s : Step cfg m) (ws : List Nat) (fits : ws.length ≤ 14) :
    Physical.putWords (erase s) (out + 8) ws = erase (putWords s (out + 8) ws) := by
  unfold Physical.putWords putWords
  apply List.foldl_rel (r := fun x y => x = erase y) rfl
  rintro ⟨v,i⟩ hi _ t rfl
  have lt : i < ws.length + 0 := List.snd_lt_of_mem_zipIdx hi
  change Physical.putField (erase t) (out + 8 + 4*i) 4 v =
    erase (putField t (out + 8 + 4*i) 4 v)
  rw [Nat.add_assoc]
  exact slotScalar addr _ _ _ _ (by omega)

private theorem results {p : Prop} [Decidable p]
    {x y : Kernel.Spec.Ena.Step cfg m × Nat} {a b : Step cfg m × Nat}
    (left : x = Prod.map erase id a) (right : y = Prod.map erase id b) :
    (if p then x else y) = Prod.map erase id (if p then a else b) := by
  split <;> assumption

private theorem branch {p : Prop} [Decidable p] (x y : Step cfg m) :
    (if p then erase x else erase y) = erase (if p then x else y) := by
  split <;> rfl

private theorem createCompletion (s : Step cfg m) (cmd : ByteArray)
    (addr : ∀ j < 64, cfg.writable (BitVec.ofNat 64 (out+j))) :
    Physical.createCq (erase s) cmd out = Prod.map erase id (createCq s cmd out) := by
  cases h : nextFreeCqId s.nic <;>
    simp (disch := decide) only [Physical.createCq,createCq,Id.run,pure,bind,nic,h,
      ctrl,branch,setQueue,slotScalar addr]
  all_goals repeat' first | with_reducible apply results | rfl

private theorem createSubmission (s : Step cfg m) (cmd : ByteArray)
    (addr : ∀ j < 64, cfg.writable (BitVec.ofNat 64 (out+j))) :
    Physical.createSq (erase s) cmd out = Prod.map erase id (createSq s cmd out) := by
  cases h : queue s.nic (field cmd 4 1 == 0x20) <;>
    simp (disch := decide) only [Physical.createSq,createSq,Id.run,pure,nic,h,
      ctrl,branch,setQueue,slotScalar addr]
  all_goals repeat' first | with_reducible apply results | rfl

private theorem destroySubmission (s : Step cfg m) (cmd : ByteArray) :
    Physical.destroySq (erase s) cmd = Prod.map erase id (destroySq s cmd) := by
  cases h : queue s.nic (field cmd 6 1 / 32 == 1) <;>
    simp only [Physical.destroySq,destroySq,Id.run,pure,nic,h,ctrl,branch,setQueue]
  all_goals repeat' first | with_reducible apply results | rfl

private theorem destroyCompletion (s : Step cfg m) (cmd : ByteArray) :
    Physical.destroyCq (erase s) cmd = Prod.map erase id (destroyCq s cmd) := by
  cases tx : s.nic.tx <;> cases rx : s.nic.rx <;>
    cases extra : s.nic.ctrl.extraCqs.contains (field cmd 4 2) <;>
    simp only [Physical.destroyCq,destroyCq,Id.run,pure,nic,tx,rx,extra,
      Bool.false_eq_true,ite_false,ite_true]
  all_goals repeat' first | with_reducible apply results | rfl

private theorem hostAccess (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) {a : Nat} (base : a = 0x1608000) :
    Physical.hostValid cfg m a = hostValid cfg m a := by
  have fits : cfg.inDma a 196 = true := by
    unfold Config.inDma Config.dmaEnd Config.dmaBase
    rw [base,dma]
    rfl
  simp only [Physical.hostValid,hostValid,fits,Bool.true_and]

private theorem rssAccess (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) {cmd : ByteArray}
    (base : field cmd 8 8 = 0x1609000) :
    Physical.rssValid cfg m cmd = rssValid cfg m cmd := by
  have fits : cfg.inDma (field cmd 8 8) 512 = true := by
    unfold Config.inDma Config.dmaEnd Config.dmaBase
    rw [base,dma]
    rfl
  simp only [Physical.rssValid,rssValid,fits,Bool.and_true]

theorem command (s : Step cfg m) (cmd : ByteArray) (out : Nat)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (safe : DmaRun.SafeCommand cmd)
    (addr : ∀ j < 64, cfg.writable (BitVec.ofNat 64 (out+j))) :
    Physical.adminCommand (erase s) cmd out = Prod.map erase id (adminCommand s cmd out) := by
  simp only [Physical.adminCommand,adminCommand,nic,ram]
  split
  · rename_i op
    rw [op]
    exact createSubmission s cmd addr
  · rename_i op
    rw [op]
    exact destroySubmission s cmd
  · rename_i op
    rw [op]
    exact createCompletion s cmd addr
  · rename_i op
    rw [op]
    exact destroyCompletion s cmd
  · rename_i op
    simp (disch := first | decide | (simp only [List.length_cons,List.length_nil]; decide))
      only [op,slotScalar addr,slotMac addr,slotWords addr]
    apply results
    · rfl
    split
    all_goals first
      | (rename_i f; rw [f]; rfl)
      | (split <;> first | contradiction | rfl)
  · rename_i op
    simp only [op]
    apply results
    · rfl
    split
    · rename_i f
      simp only [f,rssAccess dma (safe.rss op f)]
      apply results <;> rfl
    · rename_i f
      simp only [f]
      apply results <;> rfl
    · rename_i f
      simp only [f]
      apply results <;> rfl
    · rename_i f
      simp only [f,hostAccess dma (safe.host op f)]
      apply results <;> rfl
    · split <;> first | contradiction | rfl
  · split <;> first | contradiction | rfl

end Kernel.Proofs.Direct.Service.Replay
