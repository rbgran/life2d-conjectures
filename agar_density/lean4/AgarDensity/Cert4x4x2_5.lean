import AgarDensity.Tables4x4x2

namespace AgarDensity

def bs44_5 : ByteArray := buildReachChunk 5

theorem reach_chunk_5 : checkReachChunk 5 bs44_5 = true := by
  native_decide

theorem score_chunk_5 : checkScoreChunk 5 bs44_5 = true := by
  native_decide

end AgarDensity
